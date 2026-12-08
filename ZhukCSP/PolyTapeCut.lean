import ZhukCSP.PolyTapeAssembly
import ZhukCSP.PolyTapePin
import ZhukCSP.PolyLinearDriver

namespace ZhukCSP.PolyFieldTape

open Search PolySolve PolyMeter PolyBitCost PolyGaussian PolyLaws PolyLaws.Parameters PolyMixed Gaussian

variable {w : Op (Fin d) (a+2)} {D : State n d}

structure Next (s : ParameterState w D) (c : Coordinates s.params) (r : Learned s.params.p s.params.dim) where
  state : ParameterState w D
  tape : Coordinates state.params
  chosen : s.cut r = some state
  bounded : ∀ {B fuel}, c.Bounded B (fuel+1) → (∀ i, s.params.dim i ≤ B) → tape.Bounded B fuel

def blockPlan (s : ParameterState w D) (r : Learned s.params.p s.params.dim) (i : Fin s.params.blocks) :=
  let _ : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  let tag := PolyBitScans.indexEq r.1 i
  if ok : tag.1 = true then
    have same : r.1 = i := (PolyBitScans.indexEq_ok _ _).mp ok
    let z := assembleRow (same ▸ r.2 : Row (ZMod (s.params.p i)) (s.params.dim i))
    (z.1,tag.2+z.2+1)
  else
    let z := freePlan (s.params.p i) (s.params.dim i)
    (some z.1,tag.2+z.2+1)

theorem blockPlan_ok (s : ParameterState w D) (r : Learned s.params.p s.params.dim) (i : Fin s.params.blocks) :
    let _ : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
    (blockPlan s r i).1.map Plan.family = parametrize (s.params.dim i) (cutRows r i) := by
  let _ : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  simp only [blockPlan,PolyBitScans.indexEq_ok,cutRows]
  split
  · simp only [assembleRow_ok,assemble_family]
  · rw [← assemble_family,assemble_empty]

private def checkBlocks {k : Nat} {α : Fin k → Type} (bs : ∀ i, Option (α i) × Nat) :=
  PolyBitScans.all Finset.univ (fun i => ((bs i).1.isSome,1))

private theorem checkBlocks_ok {k : Nat} {α : Fin k → Type} (bs : ∀ i, Option (α i) × Nat) :
    (checkBlocks bs).1 = true ↔ ∀ i, (bs i).1.isSome := by simp [checkBlocks,PolyBitScans.all_ok]

private theorem checkBlocks_bits {k : Nat} {α : Fin k → Type} (bs : ∀ i, Option (α i) × Nat) :
    (checkBlocks bs).2 ≤ 4*k+2 := by
  simpa [checkBlocks,Nat.mul_comm] using PolyBitScans.all_bits Finset.univ
    (fun i => ((bs i).1.isSome,1)) (fun _ _ => Nat.le_refl 1)

def tapeCut (s : ParameterState w D) (c : Coordinates s.params) (r : Learned s.params.p s.params.dim) :
    {result : Option (Next s c r) // result.map Next.state = s.cut r} × Nat := by
  let P := s.params
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  let bs := blockBuffer (blockPlan s r)
  have valid i : (bs i).1.map Plan.family = parametrize (P.dim i) (cutRows r i) := by
    simp only [bs,blockBuffer_eq]; exact blockPlan_ok _ _ _
  let flags := checkBlocks bs
  let work := (∑ i, (bs i).2)+flags.2
  if passed : flags.1 = true then
    have ok := (checkBlocks_ok bs).mp passed
    let plans i := (bs i).1.get (ok i)
    have mem i : some (plans i).family = parametrize (P.dim i) (cutRows r i) := by
      have yes : some (plans i) = (bs i).1 := Option.some_get (ok i)
      exact (congrArg (Option.map Plan.family) yes).trans (valid i)
    let hom i := eval_sum (s.scalar i) (mem i).symm
    let Q := P.substitute (fun i => (plans i).family) hom
    let z : ParameterState w D := ⟨Q,⟨s.layout.width,s.layout.address,s.layout.modulus,s.layout.covers⟩,s.scalar⟩
    have result : s.cut r = some z := by
      unfold ParameterState.cut; dsimp only
      have hit i : parametrize (s.params.dim i) (cutRows r i) = some (plans i).family := (mem i).symm
      split
      next h =>
        let f i := (blockBuffer (fun b => parametrize (P.dim b) (cutRows r b)) i).get (h i)
        have eqF : f = fun i => (plans i).family := by
          funext i
          apply Option.some_injective
          exact (Option.some_get (h i)).trans ((congrFun (blockBuffer_eq _) i).trans (hit i))
        let make (g : ∀ i, Family (ZMod (P.p i)) (P.dim i))
            (sum : ∀ i (x : Fin (a+2) → Tuple (ZMod (P.p i)) (g i).dim),
              (g i).eval (∑ j,x j) = ∑ j,(g i).eval (x j)) : ParameterState w D :=
          ⟨P.substitute g sum,⟨s.layout.width,s.layout.address,s.layout.modulus,s.layout.covers⟩,s.scalar⟩
        change some (make f _) = some (make (fun i => (plans i).family) _)
        congr 2
      next h => exact False.elim (h (fun i => by rw [blockBuffer_eq,hit]; rfl))
    let next : Next s c r := ⟨z,c.extend plans hom,result,fun bound dim => bound.extend _ _ dim⟩
    exact (⟨some next,result.symm⟩,work)
  else
    have dead : ¬ ∀ i, (parametrize (s.params.dim i) (cutRows r i)).isSome := by
      intro live; apply passed; apply (checkBlocks_ok bs).mpr; intro i
      have eqn := valid i; have val := live i
      rw [← eqn,Option.isSome_map] at val; exact val
    have stop : s.cut r = none := by
      unfold ParameterState.cut; simp only [blockBuffer_eq]; exact dite_eq_right dead
    exact (⟨none,stop.symm⟩,work)

theorem tapeCut_work (s : ParameterState w D) (c : Coordinates s.params) (r : Learned s.params.p s.params.dim) :
    (tapeCut s c r).2 = (∑ i, (blockPlan s r i).2)+(checkBlocks (blockPlan s r)).2 := by
  unfold tapeCut; dsimp only; split <;> simp [blockBuffer_eq]

theorem tapeCut_bits (s : ParameterState w D) (c : Coordinates s.params) (r : Learned s.params.p s.params.dim)
    (g : Geometry B s) : (tapeCut s c r).2 ≤ 100*(B+1)^3 := by
  have part (i : Fin s.params.blocks) : (blockPlan s r i).2 ≤ 80*(B+1)^2 := by
    let _ : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
    have dim : s.params.dim i ≤ B :=
      (Finset.single_le_sum (f := s.params.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans g.dimension
    have tag := PolyBitScans.indexEq_bits r.1 i
    have lg := (Nat.log2_le_self _).trans g.blocks
    unfold blockPlan; dsimp only; split
    next h =>
      let row := ((PolyBitScans.indexEq_ok _ _).mp h) ▸ r.2
      have cost := assembleRow_bits (row : Row (ZMod (s.params.p i)) (s.params.dim i))
      have grow : (s.params.dim i+2)*(12*s.params.p i+12) ≤ (B+2)*(12*B+12) := by gcongr; exact g.prime _
      change _+(assembleRow row).2+1 ≤ _
      ring_nf at grow cost ⊢; omega
    next =>
      simp only [freePlan_bits]; ring_nf; omega
  rw [tapeCut_work]
  have bound := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin s.params.blocks))) => part i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at bound
  have full := bound.trans (Nat.mul_le_mul_right _ g.blocks)
  have flags := checkBlocks_bits (blockPlan s r)
  have count := g.blocks
  apply (Nat.add_le_add full flags).trans
  ring_nf; omega

end ZhukCSP.PolyFieldTape
