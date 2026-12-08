import ZhukCSP.LinearStrategyBlocks
import Mathlib.Order.Preorder.Finite

namespace ZhukCSP

/-- Varying one argument on the sum side translates a fiber injectively
into the output fiber. All other coordinates keep their chosen neighbors. -/
theorem sum_fiber_translate [AddCommGroup G] {v : Op A k} {R : A → G → Prop}
    (cl : Compatible (singleAlg v) (singleAlg (sumOp k)) R)
    (x : Fin k → A) (y : Fin k → G) (edge : ∀ i, R (x i) (y i)) (i : Fin k) {z} (hz : R (x i) z) :
    R (v x) (sumOp k y + (z-y i)) := by
  classical
  let t (j) := y j + if j = i then z-y i else 0
  have mem (j) : R (x j) (t j) := by
    by_cases e : j = i
    · subst j; simpa [t] using hz
    · simpa [t,e] using edge j
  simpa [singleAlg,sumOp,t,Finset.sum_add_distrib] using cl () x t mem

noncomputable def fiberCount {A G : Type} (R : A → G → Prop) (a : A) := Nat.card {z // R a z}

theorem fiberCount_le_output [Finite G] [AddCommGroup G] {w : Op A k} {R : A → G → Prop}
    (cl : Compatible (singleAlg w) (singleAlg (sumOp k)) R) (total : ∀ a, ∃ z, R a z)
    (x : Fin k → A) (i : Fin k) : fiberCount R (x i) ≤ fiberCount R (w x) := by
  classical
  choose y edge using fun j => total (x j)
  let f (z : {z // R (x i) z}) : {z // R (w x) z} := ⟨_,sum_fiber_translate cl x y edge i z.property⟩
  apply Nat.card_le_card_of_injective f
  intro z t e
  exact Subtype.ext (sub_left_inj.mp (add_left_cancel (congrArg Subtype.val e :
    sumOp k y + (z.val-y i) = sumOp k y + (t.val-y i))))

/-- Zhuk 7.22. Inputs with maximal fiber size form a binary absorber,
so every fiber has that size when the first carrier is binary-free. -/
theorem linear_fiberCount_eq [Finite A] [Finite G] [AddCommGroup G] {w : Op A (m+2)} {R : A → G → Prop}
    (bf : BinaryFree (singleAlg w)) (cl : Compatible (singleAlg w) (singleAlg (sumOp (m+2))) R)
    (total : ∀ a, ∃ z, R a z) (a b : A) : fiberCount R a = fiberCount R b := by
  classical
  let : Nonempty A := ⟨a⟩
  obtain ⟨c,hc⟩ := Finite.exists_max (fiberCount R)
  let U : Set A := {x | fiberCount R c ≤ fiberCount R x}
  have keep (x : Fin (m+2) → A) (i : Fin (m+2)) (h : x i ∈ U) : w x ∈ U :=
    le_trans h (fiberCount_le_output cl total x i)
  let t : Term (oneOpSig (m+2)) (Fin 2) := .app () (fun i : Fin (m+2) => if i = 0 then .var 0 else .var 1)
  have abs : BinaryAbsorbs (singleAlg w) U := by
    refine ⟨by decide,Set.subset_univ _,fun _ x h => keep x 0 (h (0 : Fin (m+2))),fun _ _ _ => trivial,t,?_⟩
    intro x j _ good
    let y (i : Fin (m+2)) := if i = 0 then x 0 else x 1
    have eqn : t.eval (singleAlg w) x = w y := by
      apply congrArg w; funext i
      change Fin (m+2) at i
      change (if i = 0 then Term.var 0 else Term.var 1).eval (singleAlg w) x = _
      by_cases e : i = 0 <;> simp [Term.eval,e,y]
    rw [eqn]
    fin_cases j
    · exact keep y 1 (by simpa [y] using good 1 (by decide))
    · exact keep y 0 (by simpa [y] using good 0 (by decide))
  have all := Set.eq_univ_iff_forall.mp (bf U abs ⟨c,le_refl (fiberCount R c)⟩)
  exact (le_antisymm (hc a) (all a)).trans (le_antisymm (hc b) (all b)).symm

/-- Zhuk 7.24. In a common column the translations at its repeated
constant input are identities. Equal cardinalities force coincident fibers. -/
theorem linear_fibers_rectangular [Finite A] [Finite G] [AddCommGroup G] {w : Op A (m+2)}
    (hi : Idempotent (sumOp (K := G) (m+2))) {R : A → G → Prop} (bf : BinaryFree (singleAlg w))
    (cl : Compatible (singleAlg w) (singleAlg (sumOp (m+2))) R)
    (total : ∀ a, ∃ z, R a z) : RectangularAt R := by
  classical
  intro a b y z ay by' bz
  let x := spike (0 : Fin (m+2)) a b
  have ey (j) : R (x j) y := by by_cases e : j = 0 <;> simp [x,spike,e,ay,by']
  let := Fintype.ofFinite G
  let fiber (a : A) : Finset G := {g | R a g}.toFinset
  have counts (v : A) : (fiber v).card = fiberCount R v := by
    dsimp only [fiber]
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card]; rfl
  have incl (i : Fin (m+2)) : fiber (x i) ⊆ fiber (w x) := by
    intro g hg; have h := sum_fiber_translate cl x (fun _ => y) ey i (z := g) (by simpa [fiber] using hg)
    rw [hi y,add_sub_cancel] at h
    exact Set.mem_toFinset.mpr h
  have eqn (i : Fin (m+2)) : fiber (x i) = fiber (w x) := by
    apply Finset.eq_of_subset_of_card_le (incl i)
    rw [counts,counts]; exact (linear_fiberCount_eq bf cl total (w x) (x i)).le
  have e := (eqn 0).trans (eqn 1).symm
  have ez : z ∈ fiber (x 0) := by simpa [fiber,x,spike] using bz
  simpa [fiber,x,spike] using (e ▸ ez : z ∈ fiber (x 1))

end ZhukCSP
