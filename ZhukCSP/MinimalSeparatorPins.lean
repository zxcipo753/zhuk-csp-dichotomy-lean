import ZhukCSP.SameCarrierObstructions
import ZhukCSP.RelativePCPinFamilies

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B P : Subalg X}

omit [Nonempty X] in
/-- A finite infeasible family has a nonempty subfamily for which deleting
any one pin gives an actual witness in the prescribed parent. -/
theorem minimal_missing_pins {I : Type} [Finite I] (P : Subalg X) (U : I → Subalg X)
    (miss : ¬ ∃ x ∈ P.elts, ∀ i, x ∈ (U i).elts) :
    ∃ J : Set I, J.Nonempty ∧ (¬ ∃ x ∈ P.elts, ∀ j : J, x ∈ (U j.val).elts) ∧
      ∀ j : J, ∃ x ∈ P.elts, ∀ k : J, k ≠ j → x ∈ (U k.val).elts := by
  classical
  let bad (J : Set I) := ¬ ∃ x ∈ P.elts, ∀ j ∈ J, x ∈ (U j).elts
  obtain ⟨J,_,minJ⟩ := exists_minimal_subset (P := bad) (U := Set.univ)
    (fun ⟨x,px,all⟩ => miss ⟨x,px,fun i => all i trivial⟩)
  have dead : ¬ ∃ x ∈ P.elts, ∀ j : J, x ∈ (U j.val).elts :=
    fun ⟨x,px,all⟩ => minJ.1 ⟨x,px,fun i hi => all ⟨i,hi⟩⟩
  refine ⟨J,?_,dead,?_⟩
  · obtain ⟨a,pa⟩ := P.live
    exact Classical.byContradiction fun empty => dead ⟨a,pa,fun j => (empty ⟨_,j.property⟩).elim⟩
  · intro j; by_contra! failed
    have smaller : bad (J \ {j.val}) := by
      rintro ⟨x,px,all⟩
      obtain ⟨k,ne,out⟩ := failed x px
      exact out (all _ ⟨k.property,fun eqn => ne (Subtype.ext eqn)⟩)
    exact (minJ.2 smaller Set.sdiff_subset j.property).2 rfl

/-- All members of a minimal obstruction of size at least two are linear
when the original dividing pins have a common point on the same parent.
A rigid obstruction would give identical kernels, hence identical fibres. -/
theorem minimal_separating_family_linear {I : Type} [Fintype I] [Nontrivial I]
    (br : Strong B (Subalg.full X)) (pr : Strong P (Subalg.full X)) (pb : P.elts ⊆ B.elts)
    (U : I → Subalg X) {σ : I → Congruence (algebra X)} {t : I → DividingType}
    (step : ∀ i, StepAt (.factor (t i)) (σ i) (U i) B) (typed : ∀ i, t i ≠ .dividing)
    (common : ∃ a, ∀ i, a ∈ (U i).elts)
    (miss : ¬ ∃ x ∈ P.elts, ∀ i, x ∈ (U i).elts)
    (del : ∀ i, ∃ x ∈ P.elts, ∀ j, j ≠ i → x ∈ (U j).elts) : ∀ i, t i = .linear := by
  classical
  have hit (i : I) : (P.elts ∩ (U i).elts).Nonempty := by
    obtain ⟨j,ne⟩ := exists_ne i; obtain ⟨x,px,ok⟩ := del j
    exact ⟨x,px,ok i ne.symm⟩
  have out (i : I) : ∃ x ∈ P.elts, x ∉ (U i).elts := by
    obtain ⟨x,px,ok⟩ := del i
    exact ⟨x,px,fun xi => miss ⟨x,px,fun j => (eq_or_ne j i).elim (fun e => e ▸ xi) (ok j)⟩⟩
  let V i := P.meet (U i) (hit i)
  have st (i) : StepAt (.factor (t i)) (σ i) (V i) P :=
    strict_pin_trace pr br pb (step i) (hit i) (out i)
  obtain h | h | h | h := same_carrier_four_obstructions (Fintype.one_lt_card_iff_nontrivial.mpr ‹_›)
    (fun _ => pr) st (fun i e => typed i (StrongType.factor.inj e))
    (fun ⟨x,ok⟩ => miss ⟨x,(ok (Classical.choice inferInstance)).1,fun i => (ok i).2⟩)
    (fun i => by obtain ⟨x,px,ok⟩ := del i; exact ⟨x,px,fun j ne => ⟨px,ok j ne⟩⟩)
  · exact fun i => by cases h i
  · exact fun i => by cases h.2 i
  · exact fun i => StrongType.factor.inj (h.1 i)
  · obtain ⟨a,all⟩ := common
    let i : I := Classical.choice inferInstance
    obtain ⟨x,px,xi⟩ := hit i
    have eqn (j : I) : (σ j).r x a := by
      rw [h.2.2 j i]
      obtain ⟨_,F,det,_,_,_,q,cls⟩ := step i
      exact (det _ _).mpr (((Set.ext_iff.mp cls x).mp xi).2.trans (((Set.ext_iff.mp cls a).mp (all i)).2.symm))
    exact (miss ⟨x,px,fun j => factor_pin_stable (step j) (pb px) (all j) (eqn j)⟩).elim

end ZhukCSP.Simplified
