import ZhukCSP.PrimBacksub
import ZhukCSP.PolyGaussianMaps

namespace ZhukCSP.StoredGaussian

open Gaussian

/-- Back-substitution instructions for a whole affine solution space. Free
columns consume a parameter and pivot columns recover a value from the suffix. -/
inductive Basis (p : Nat) : Nat → Nat → Type where
  | empty : Basis p 0 0
  | free : Basis p n k → Basis p (n+1) (k+1)
  | pivot : Row (Scalar p) (n+1) → Basis p n k → Basis p (n+1) k

abbrev Family (p n : Nat) := (k : Nat) × Basis p n k

def Basis.interpret [Fact (p+1).Prime] : Basis p n k → Tuple (Scalar p) k → Tuple (Scalar p) n
  | .empty, x => x
  | .free rest, x => Fin.cons (x 0) (rest.interpret (Fin.tail x))
  | .pivot r rest, x => Gaussian.extend (some r) (rest.interpret x)

def Family.model [Fact (p+1).Prime] (G : Family p n) : PolyGaussian.Family (Scalar p) n :=
  ⟨G.1,G.2.interpret⟩

theorem Basis.interpret_heap [Fact (p+1).Prime] (G : Basis p n k) (x y z : Tuple (Scalar p) k) :
    G.interpret (x-y+z) = G.interpret x - G.interpret y + G.interpret z := by
  induction G with
  | empty => rfl
  | free rest ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (Fin.tail x) (Fin.tail y) (Fin.tail z)) j
  | pivot r rest ih =>
    change extend (some r) (rest.interpret (x-y+z)) = _
    rw [ih]
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp only [Basis.interpret,extend,Fin.cons_zero,Pi.add_apply,Pi.sub_apply,Row.dot,
      mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,div_eq_mul_inv]
    ring

def tailPoint (x : Vector α (k+1)) : Prim (Vector α k) :=
  Prim.tabulate k fun i => Prim.seq (nextIndex i) (Prim.read x)

theorem tailPoint_get (x : Vector α (k+1)) :
    (tailPoint x).1.get = Fin.tail x.get := funext (fun i => Prim.tabulate_get _ i)

theorem tailPoint_cost (x : Vector α (k+1)) : (tailPoint x).2 ≤ 2+k*7 :=
  Prim.tabulate_cost _ 2 (fun _ => Nat.le_refl 2)

def Basis.eval (F : FieldBook p) : Basis p n k → Vector (Scalar p) k → Prim (Vector (Scalar p) n)
  | .empty, x => Prim.seq Prim.tag fun _ => Prim.ret x
  | .free rest, x => do
    let _ ← Prim.tag
    let a ← Prim.read x 0
    let tail ← tailPoint x
    let values ← Prim.call fun _ => rest.eval F tail
    prepend a values
  | .pivot r rest, x => do
    let _ ← Prim.tag
    let values ← Prim.call fun _ => rest.eval F x
    recover F (some r) values

theorem Basis.eval_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (G : Basis p n k) (x : Vector (Scalar p) k) : (G.eval F x).1.get = G.interpret x.get := by
  induction G with
  | empty => rfl
  | free rest ih =>
    change (prepend (x.get 0) (rest.eval F (tailPoint x).1).1).1.get = _
    rw [prepend_get,ih,tailPoint_get]
    rfl
  | pivot r rest ih =>
    change (recover F (some r) (rest.eval F x).1).1.get = _
    exact (recover_value ok (some r) (rest.eval F x).1).trans (congrArg (Gaussian.extend (some r)) (ih x))

theorem Basis.dim_le (G : Basis p n k) : k ≤ n := by
  induction G with
  | empty => exact Nat.le_refl 0
  | free _ ih => exact Nat.succ_le_succ ih
  | pivot _ _ ih => exact ih.step

theorem Basis.eval_cost (F : FieldBook p) (G : Basis p n k) (x : Vector (Scalar p) k) :
    (G.eval F x).2 ≤ 20*(n+1)^2 := by
  induction G with
  | empty => exact (by decide : 1 ≤ 20*(0+1)^2)
  | @free n k rest ih =>
    let tail := (tailPoint x).1
    have a := tailPoint_cost x
    have b := ih tail
    have c := prepend_cost (x.get 0) (rest.eval F tail).1
    have small := rest.dim_le
    change 1+(1+((tailPoint x).steps+((1+(rest.eval F tail).steps)+(prepend (x.get 0) (rest.eval F tail).1).steps))) ≤ _
    nlinarith only [a,b,c,small,Nat.zero_le n]
  | @pivot n k r rest ih =>
    have b := ih x
    have c := recover_cost F (some r) (rest.eval F x).1
    change 1+((1+(rest.eval F x).steps)+(recover F (some r) (rest.eval F x).1).steps) ≤ _
    nlinarith only [b,c,Nat.zero_le n]

def prependBasis (q : Option (Row (Scalar p) (n+1))) (rest : Option (Family p n)) :
    Prim (Option (Family p (n+1))) := do
  let _ ← Prim.tag
  match rest with
  | none => return none
  | some g =>
    let _ ← Prim.tag
    match q with
    | some r => return some ⟨g.1,.pivot r g.2⟩
    | none => Prim.seqEq (Prim.add g.1 1) fun k eqn =>
        Prim.ret (some ⟨k,eqn.symm ▸ Basis.free g.2⟩)

def buildFamily (F : FieldBook p) :
    (n : Nat) → List (Row (Scalar p) n) → Prim (Option (Family p n)) :=
  Prim.down (ctx := fun n => List (Row (Scalar p) n))
    (fun rs => do
      let bad ← Prim.anyList nonzero rs
      Prim.branch bad (fun _ => Prim.ret none) (fun _ => Prim.ret (some ⟨0,.empty⟩)))
    (fun _ rs prev => do
      let q ← findPivot rs
      let next ← lower F q rs
      let rest ← prev next
      prependBasis q rest)

theorem buildFamily_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (n : Nat) (rs : List (Row (Scalar p) n)) :
    (buildFamily F n rs).1.map Family.model = PolyGaussian.parametrize n rs := by
  induction n with
  | zero =>
    have bad : (Prim.anyList nonzero rs).1 = true ↔ ∃ r ∈ rs, r.rhs ≠ 0 := by
      rw [Prim.anyList_spec]
      apply exists_congr
      intro r
      apply and_congr_right'
      change (! (Prim.equal r.rhs 0).1) = true ↔ _
      rw [Bool.not_eq_true',← Bool.not_eq_true]
      exact not_congr (Prim.equal_spec _ _)
    have yes : rs.all (fun r => decide (r.rhs = 0)) = true ↔ ¬ ∃ r ∈ rs, r.rhs ≠ 0 := by simp
    change Option.map Family.model (Prim.branch (Prim.anyList nonzero rs).1 (fun _ => Prim.ret none) (fun _ => Prim.ret (some (⟨0,.empty⟩ : Family p 0)))).1 = _
    rw [PolyGaussian.parametrize]
    cases h : (Prim.anyList nonzero rs).1 with
    | true => rw [ite_eq_right (fun z => yes.mp z (bad.mp h))]; rfl
    | false =>
      rw [ite_eq_left (yes.mpr (fun z => Bool.noConfusion (h.symm.trans (bad.mpr z))))]
      rfl
  | succ n ih =>
    let q := (findPivot rs).1
    let next := (lower F q rs).1
    let rest := (buildFamily F n next).1
    have pv : q = pivot rs := findPivot_value rs
    have low : next = descend (pivot rs) rs :=
      (lower_value ok q rs).trans (congrArg (fun j => descend j rs) pv)
    have recurs : rest.map Family.model = PolyGaussian.parametrize n (descend (pivot rs) rs) :=
      (ih next).trans (congrArg _ low)
    change (prependBasis q rest).1.map Family.model = _
    rw [PolyGaussian.parametrize,← recurs,← pv]
    cases rest <;> cases q <;> rfl

theorem buildFamily_cost (F : FieldBook p) (n : Nat) (rs : List (Row (Scalar p) n)) :
    (buildFamily F n rs).2 ≤ 30*(rs.length+1)*(n+1)^2 := by
  induction n with
  | zero =>
    have scan := Prim.anyList_cost (@nonzero p) rs 3 (fun _ => Nat.le_refl 3)
    change 1+((Prim.anyList nonzero rs).steps+(Prim.branch _ _ _).steps) ≤ _
    cases (Prim.anyList nonzero rs).1 <;> simp only [Prim.branch,Prim.ret] <;> omega
  | succ n ih =>
    let q := (findPivot rs).1
    let next := (lower F q rs).1
    let rest := (buildFamily F n next).1
    have same : next.length = rs.length := by
      change (lower F q rs).1.length = _
      cases q with
      | none => exact (congrArg List.length (Prim.mapList_result tailRow rs)).trans (List.length_map ..)
      | some r => exact (congrArg List.length (Prim.mapList_result (reduceRow F r) rs)).trans (List.length_map ..)
    have rc := ih next
    rw [same] at rc
    have fc := findPivot_cost rs
    have lc := lower_cost F q rs
    have add : (prependBasis q rest).steps ≤ 3 := by cases rest <;> cases q <;> exact of_decide_eq_true rfl
    change 1+(1+((findPivot rs).steps+((lower F q rs).steps+((1+(buildFamily F n next).steps)+(prependBasis q rest).steps)))) ≤ _
    nlinarith only [rc,fc,lc,add,Nat.zero_le rs.length,Nat.zero_le n,Nat.zero_le (rs.length*n)]

/-- Every solution occurs as a back-substitution of some stored parameter vector. -/
theorem buildFamily_range [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (rs : List (Row (Scalar p) n)) (x : Tuple (Scalar p) n) :
    (∃ G ∈ (buildFamily F n rs).1, ∃ u : Vector (Scalar p) G.1, (G.2.eval F u).1.get = x) ↔
      Gaussian.Satisfies rs x := by
  rw [← PolyGaussian.range_spec n rs x,← buildFamily_value ok]
  constructor
  · rintro ⟨G,hG,u,hu⟩
    exact ⟨G.model,Option.mem_map_of_mem _ hG,u.get,(G.2.eval_value ok u).symm.trans hu⟩
  · rintro ⟨_,hG,u,hu⟩
    obtain ⟨G,mem,rfl⟩ := Option.map_eq_some_iff.mp hG
    change Tuple (Scalar p) G.1 at u
    refine ⟨G,mem,Vector.ofFn u,?_⟩
    rw [Basis.eval_value ok,show (Vector.ofFn u).get = u from funext (fun i => Vector.getElem_ofFn ..)]
    exact hu

end ZhukCSP.StoredGaussian
