import ZhukCSP.SeparatingSubboxes
import ZhukCSP.SinglePinSeparators

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

/-- Lemma 25 for arbitrary ML, MPC, or mixed MD children. Every off-kernel
pair has a tag of the requested type above the maximal separator. Its star
contains the square of the original strong parent. -/
theorem original_parent_separator_tag (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) {a b} (off : ¬ F.kernel.r a b) :
    ∃ τ, ParentStarTag t B τ ∧ (∀ x y, F.kernel.r x y → τ.r x y) ∧ ¬ τ.r a b := by
  obtain ⟨E,_,se,⟨σ,pin⟩ | ⟨box,ty⟩⟩ := maximal_separator_subbox F br dr st hit sep
  · exact maximal_separator_tag F br dr (single_multi_step (separated_single_pin_image F br dr pin hit se.1)) hit se off
  · obtain ⟨τ,tag,above,apart⟩ := linear_maximal_separator_tag F br dr box hit se off
    refine ⟨τ,⟨?_,tag.2⟩,above,apart⟩
    cases t with
    | linear => exact tag.1
    | dividing => exact ⟨tag.1.1,trivial⟩
    | pc => exact (ty rfl).elim

/-- Finite-meet form of Lemma 25 for the maximal congruence as given,
with all constituent stars bounded on the original parent. -/
theorem maximal_separator_parent_meet (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    {σ : Congruence (algebra X)} (sep : MaximalSeparator C D σ) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → Congruence (algebra X)),
      (∀ i, ParentStarTag t B (τ i)) ∧ ∀ x y, σ.r x y ↔ ∀ i, (τ i).r x y := by
  classical
  let F := factorOfCongruence X σ
  have eqn : F.kernel = σ := congruence_ext_rel (factor_kernel_iff σ)
  let I := {z : X × X // ¬ σ.r z.1 z.2}
  have tags (i : I) := original_parent_separator_tag F br dr st hit (eqn.symm ▸ sep)
    (show ¬ F.kernel.r i.val.1 i.val.2 from eqn.symm ▸ i.property)
  choose τ typed above off using tags
  exact ⟨I,Fintype.ofFinite I,τ,typed,fun x y => ⟨fun h i => above i x y (eqn.symm ▸ h),
    fun all => Classical.byContradiction fun e => off ⟨(x,y),e⟩ (all _)⟩⟩

theorem irreducible_separator_original_parent (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) (irr : IrreducibleCongruence F.kernel) :
    ParentStarTag t B F.kernel :=
  tag_of_irreducible_separator _ irr (fun _ _ => original_parent_separator_tag F br dr st hit sep)

end ZhukCSP.Simplified
