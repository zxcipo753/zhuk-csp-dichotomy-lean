import ZhukCSP.PolyPaidRegular

namespace ZhukCSP.PolyMeter

open Search Gaussian PolyGaussian PolyBitCost PolyLaws PolyLaws.Parameters PolySolve PolyMixed PolyWeakening

/-- The pivot scan and dense elimination are shared by parameterization
and decision. Keep the free/forced back-substitution steps in the result. -/
def familyMachine [Field K] [DecidableEq K] (c : Prices) :
    (n : Nat) → List (Row K n) → Option (Family K n) × Nat
  | 0,rs =>
    let scan := measuredFind (fun r : Row K 0 => decide (r.rhs ≠ 0)) rs
    (if scan.1.isNone then some ⟨0,id⟩ else none,scan.2*c.test+1)
  | n+1,rs =>
    let scan := measuredFind (fun r : Row K (n+1) => decide (r.head ≠ 0)) rs
    let rest := familyMachine c n (descend scan.1 rs)
    let fam := match scan.1 with
      | none => rest.1.map freeHead
      | some r => rest.1.map (forcedHead r)
    let charge := if scan.1.isSome then c.cell else 2*c.transfer
    (fam,scan.2*c.test + rs.length*(n+1)*charge + rest.2 + 1)

theorem family_result [Field K] [DecidableEq K] (c : Prices) (n) (rs : List (Row K n)) :
    (familyMachine c n rs).1 = parametrize n rs := by
  induction n with
  | zero =>
    simp only [familyMachine,parametrize,(measuredFind_spec _ rs).1]
    have test : (rs.find? (fun r => decide (r.rhs ≠ 0))).isNone = rs.all (fun r => decide (r.rhs = 0)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Option.isNone_iff_eq_none,List.find?_eq_none,List.all_eq_true]
      simp
    rw [test]
  | succ n ih =>
    simp only [familyMachine,parametrize,pivot,(measuredFind_spec _ rs).1,ih]
    cases rs.find? (fun r => decide (r.head ≠ 0)) <;> rfl

theorem family_bits [Field K] [DecidableEq K] (c : Prices) (n) (rs : List (Row K n)) :
    (familyMachine c n rs).2 = (machine c n rs).2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [familyMachine,machine,ih]

variable {w : Op (Fin d) (a+2)} {D : State n d}
private def pricedBlock (P : Parameters w D) (r : Learned P.p P.dim) (i : Fin P.blocks) :=
  let _ : Fact (P.p i).Prime := ⟨P.prime i⟩
  let rows := cutRows r i
  let c := (⟨addressBits (P.p i) (P.dim i) rows.length,valueBits (P.p i)⟩ : Prices)
  familyMachine c (P.dim i) rows

private def fromBlocks (s : ParameterState w D) (r : Learned s.params.p s.params.dim)
    (blocks : ∀ i, Option (Family (ZMod (s.params.p i)) (s.params.dim i)))
    (eqn : let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
           ∀ i, blocks i = parametrize (s.params.dim i) (cutRows r i)) : Option (ParameterState w D) :=
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  if ok : ∀ i, (blocks i).isSome then
    let f i := (blocks i).get (ok i)
    have found i : f i ∈ parametrize (s.params.dim i) (cutRows r i) :=
      eqn i ▸ (show f i ∈ blocks i from (Option.some_get (ok i)).symm)
    let q := s.params.substitute f (fun i => eval_sum (s.scalar i) (found i))
    some ⟨q,⟨s.layout.width,s.layout.address,s.layout.modulus,s.layout.covers⟩,s.scalar⟩
  else none

/-- Build each block descriptor once. Applying the descriptor later is
charged by the coordinate-reading and substitution schedules. -/
def measuredCut (s : ParameterState w D) (r : Learned s.params.p s.params.dim) :
    Option (ParameterState w D) × Nat :=
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  let data := blockBuffer (pricedBlock s.params r)
  (fromBlocks s r (fun i => (data i).1) (fun i => by
    dsimp only [data]; rw [blockBuffer_eq]; exact family_result ..), ∑ i, (data i).2)

theorem measuredCut_result (s : ParameterState w D) (r : Learned s.params.p s.params.dim) :
    (measuredCut s r).1 = s.cut r := by
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  let raw := blockBuffer (fun i => parametrize (s.params.dim i) (cutRows r i))
  have hr i : raw i = parametrize (s.params.dim i) (cutRows r i) := by simp [raw,blockBuffer_eq]
  change _ = fromBlocks s r raw hr
  unfold measuredCut; dsimp only
  congr 1
  funext i; simp only [raw,blockBuffer_eq,pricedBlock,family_result]

theorem measuredCut_cost (s : ParameterState w D) (r : Learned s.params.p s.params.dim) (g : Geometry B s) :
    (measuredCut s r).2 ≤ 65536*(B+1)^8 := by
  let P := s.params
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  have dim (i : Fin P.blocks) : P.dim i ≤ B := (Finset.single_le_sum (f := P.dim)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans g.dimension
  have one (i : Fin P.blocks) : (pricedBlock P r i).2 ≤ 65536*(B+1)^7 := by
    have len : (cutRows r i).length ≤ 1 := by unfold cutRows; split <;> simp
    have width : P.dim i+(cutRows r i).length+1 ≤ 2*(B+1) := by have := dim i; omega
    unfold pricedBlock; rw [family_bits]
    apply (dense_bit_complexity (P.p i) _ (cutRows r i)).2.trans
    calc
      _ ≤ 2048*(B+1)^2*(2*(B+1))^5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (g.prime i) 1) 2)) (Nat.pow_le_pow_left width 5)
      _ = _ := by ring
  have all := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin P.blocks))) => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at all
  have mul := Nat.mul_le_mul_right (65536*(B+1)^7) (g.blocks.trans (Nat.le_succ B))
  have res := all.trans (mul.trans_eq (by ring : (B+1)*(65536*(B+1)^7) = 65536*(B+1)^8))
  simpa only [measuredCut,blockBuffer_eq] using res

end ZhukCSP.PolyMeter
