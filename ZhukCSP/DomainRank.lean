import ZhukCSP.Coverings
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace ZhukCSP

noncomputable def domainShapes [Fintype V] [Fintype A] (D : Domains V A) : Finset (Finset A) := by
  classical exact Finset.univ.image (fun v : V => Finset.univ.filter (fun a : A => (v,a) ∈ D))

/-- A natural-number encoding of Zhuk's descending list of sizes of distinct
domains. The radix exceeds the number of possible domains of any given size. -/
noncomputable def shapeRank [Fintype A] (U : Finset (Finset A)) : Nat := by
  classical exact ∑ T ∈ U, (Fintype.card (Finset A) + 1) ^ T.card

theorem domainShapes_cover_subset [Fintype V] [Fintype W] [Fintype A]
    {net : J → Table V A} {child : K → Table W A} {D : Domains V A} {E : Domains W A}
    (F : ExpandedCover net D child E) : domainShapes E ⊆ domainShapes D := by
  classical
  intro T h; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  apply Finset.mem_image.mpr; refine ⟨F.parent v,Finset.mem_univ _,?_⟩
  apply Finset.ext; intro a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact (F.domain v a).symm

theorem shapeRank_cover_le [Fintype V] [Fintype W] [Fintype A]
    {net : J → Table V A} {child : K → Table W A} {D : Domains V A} {E : Domains W A}
    (F : ExpandedCover net D child E) : shapeRank (domainShapes E) ≤ shapeRank (domainShapes D) :=
  Finset.sum_le_sum_of_subset (domainShapes_cover_subset F)

theorem shapeRank_cover_eq [Fintype V] [Fintype W] [Fintype A]
    {net : J → Table V A} {child : K → Table W A} {D : Domains V A} {E : Domains W A}
    (F : ExpandedCover net D child E) (onto : Function.Surjective F.parent) :
    shapeRank (domainShapes E) = shapeRank (domainShapes D) := by
  classical
  apply congrArg shapeRank; apply Finset.Subset.antisymm (domainShapes_cover_subset F)
  intro T h; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨u,rfl⟩ := onto v
  apply Finset.mem_image.mpr; refine ⟨u,Finset.mem_univ _,?_⟩
  apply Finset.ext; intro a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]; exact F.domain u a

/-- Losing a domain decreases rank if every newly appearing domain is smaller
than that lost domain. This is the comparison used in the mutual induction
even when a covering has duplicated variables. -/
theorem shapeRank_drop [Fintype A] {U V : Finset (Finset A)} {T : Finset A}
    (lost : T ∈ U) (gone : T ∉ V) (smaller : ∀ Q ∈ V, Q ∉ U → Q.card < T.card) :
    shapeRank V < shapeRank U := by
  classical
  let b := Fintype.card (Finset A) + 1
  let w (Q : Finset A) := b ^ Q.card
  have positive : 0 < b := Nat.zero_lt_succ _
  have old : w T ≤ ∑ Q ∈ U \ V, w Q := Finset.single_le_sum (fun Q _ => Nat.zero_le (w Q))
    (Finset.mem_sdiff.mpr ⟨lost,gone⟩)
  have newlt : (∑ Q ∈ V \ U, w Q) < w T := by
    cases ht : T.card with
    | zero =>
      have empty : V \ U = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro Q h
        have h' := Finset.mem_sdiff.mp h
        have lt := smaller Q h'.1 h'.2; omega
      simp [empty,w,ht]
    | succ k =>
      have bound : (∑ Q ∈ V \ U, w Q) ≤ ∑ _Q ∈ V \ U, b ^ k := by
        apply Finset.sum_le_sum; intro Q h
        obtain ⟨hv,hu⟩ := Finset.mem_sdiff.mp h
        have le := smaller Q hv hu
        exact Nat.pow_le_pow_right positive (by omega)
      have card : (V \ U).card < b := Nat.lt_succ_of_le (Finset.card_le_univ _)
      have final := Nat.mul_lt_mul_of_pos_right card (Nat.pow_pos positive (n := k))
      simpa [w,ht,pow_succ,Nat.mul_comm] using
        lt_of_le_of_lt (by simpa using bound : (∑ Q ∈ V \ U, w Q) ≤ (V \ U).card * b ^ k) final
  change (∑ Q ∈ V, w Q) < ∑ Q ∈ U, w Q
  have hx := Finset.sum_inter_add_sum_sdiff V U w
  have hy := Finset.sum_inter_add_sum_sdiff U V w
  rw [Finset.inter_comm U V] at hy
  omega

end ZhukCSP
