import ZhukCSP.Gaussian
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Sort

namespace ZhukCSP.Gaussian

/-- A linear functional on the coordinate space is a dense row in the standard basis. -/
def functionalRow [Field K] (f : Module.Dual K (Tuple K n)) (a : Tuple K n) : Row K n :=
  ⟨Vector.ofFn (fun i => f (Pi.single i 1)),f a⟩

theorem dot_functionalRow [Field K] (f : Module.Dual K (Tuple K n)) (a x : Tuple K n) :
    (functionalRow f a).dot x = f x := by
  have h := congrArg f (pi_eq_sum_univ' x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [h]
  unfold Row.dot functionalRow
  apply Finset.sum_congr rfl; intro i _
  change (Vector.ofFn (fun i : Fin n => f (Pi.single i 1)))[i.val] * x i = _
  simp [mul_comm]

def residues (p : Nat) : List (ZMod p) := List.ofFn (fun i : Fin p => (i.val : ZMod p))

theorem mem_residues (p : Nat) [NeZero p] (a : ZMod p) : a ∈ residues p :=
  List.mem_ofFn.mpr ⟨⟨a.val,a.val_lt⟩,ZMod.natCast_zmod_val a⟩

def vectors (p : Nat) : (n : Nat) → List (Tuple (ZMod p) n)
  | 0 => [Fin.elim0]
  | n+1 => (residues p).flatMap (fun a => (vectors p n).map (Fin.cons a))

theorem mem_vectors (p : Nat) [NeZero p] (n : Nat) (x : Tuple (ZMod p) n) : x ∈ vectors p n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim _ _)
  | succ k ih =>
    exact List.mem_flatMap.mpr ⟨x 0,mem_residues _ _,List.mem_map.mpr ⟨Fin.tail x,ih _,Fin.cons_self_tail x⟩⟩

/-- Enumerate the dense equations valid on a finite relation in a fixed order.
The candidate count depends on the field and the arity of this constraint. -/
def tableEquations (p : Nat) [Fact p.Prime] (U : Finset (Tuple (ZMod p) n)) :
    List (Row (ZMod p) n) :=
  (vectors p n).flatMap (fun c => ((residues p).filter
    (fun d => decide (∀ x ∈ U, (∑ i, c i * x i) = d))).map (fun d => ⟨Vector.ofFn c,d⟩))

theorem tableEquations_spec (p : Nat) [Fact p.Prime] (U : Finset (Tuple (ZMod p) n))
    (h : HeapClosed (↑U : Set (Tuple (ZMod p) n))) (x : Tuple (ZMod p) n) :
    Satisfies (tableEquations p U) x ↔ x ∈ U := by
  classical
  have dot (c : Tuple (ZMod p) n) (d : ZMod p) (y : Tuple (ZMod p) n) :
      (Row.mk (Vector.ofFn c) d).dot y = ∑ i, c i * y i := by
    unfold Row.dot; apply Finset.sum_congr rfl; intro i _
    change (Vector.ofFn c)[i.val] * y i = _; simp
  have spec : Satisfies (tableEquations p U) x ↔
      ∀ (c : Tuple (ZMod p) n) d, (∀ y ∈ U, ∑ i, c i * y i = d) → ∑ i, c i * x i = d := by
    constructor
    · intro hr c d hc
      have m : (⟨Vector.ofFn c,d⟩ : Row (ZMod p) n) ∈ tableEquations p U :=
        List.mem_flatMap.mpr ⟨c,mem_vectors _ _ _,List.mem_map.mpr
          ⟨d,List.mem_filter.mpr ⟨mem_residues _ _,decide_eq_true hc⟩,rfl⟩⟩
      exact (dot c d x).symm.trans (hr _ m)
    · intro hr r m
      obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp m
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      exact (dot c d x).trans (hr c d (of_decide_eq_true (List.mem_filter.mp hd).2))
  rw [spec]
  constructor
  · intro eqs
    by_cases ne : U.Nonempty
    · obtain ⟨a,ha⟩ := ne
      obtain ⟨L,hL⟩ := prime_module_coset p h (a := a) ha
      apply (hL x).mpr
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).mp
      intro f hf
      have ev (y) : ∑ i, f (Pi.single i 1) * y i = f y :=
        (dot _ (f a) y).symm.trans (dot_functionalRow f a y)
      have vanish := (L.mem_dualAnnihilator f).mp hf
      have hx := eqs (fun i => f (Pi.single i 1)) (f a) (fun y hy => by
        rw [ev]; have hz := vanish (y-a) ((hL y).mp hy); exact sub_eq_zero.mp (by simpa using hz))
      rw [map_sub,sub_eq_zero,← ev x]; exact hx
    · have bad := eqs (fun _ => 0) 1 (fun y hy => (ne ⟨y,hy⟩).elim)
      simp at bad
  · exact fun hx c d hcd => hcd x hx

/-- Rank-deficient, inconsistent, free-column and nullary examples for the executable solver. -/
theorem gaussian_examples :
    (solve (K := ZMod 3) 2 [⟨#v[0,1],2⟩,⟨#v[0,2],1⟩]).map (fun x => (x 0,x 1)) = some (0,2) ∧
    (solve (K := ZMod 3) 1 [⟨#v[1],0⟩,⟨#v[1],1⟩]).isSome = false ∧
    (solve (K := ZMod 3) 0 [⟨#v[],1⟩]).isSome = false := by
  simp [solve,pivot,descend,extend,eliminate,Row.tail,Row.dot,Row.head]
  decide +kernel

end ZhukCSP.Gaussian
