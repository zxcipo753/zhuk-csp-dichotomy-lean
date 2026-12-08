import ZhukCSP.FirstDisjointSteps
import ZhukCSP.MultiStrongBoxes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

/-- All ambient congruences of the given type whose star covers the parent
square. No separation of distinct parent elements is required. -/
def ParentStarTag (t : DividingType) (B : Subalg X) (σ : Congruence (algebra X)) : Prop :=
  t.matches (factorOfCongruence X σ).target ∧ ∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar σ a b

def StarTagAgreement (t : DividingType) (B : Subalg X) (x y : X) : Prop :=
  ∀ σ, ParentStarTag t B σ → σ.r x y

omit [Nonempty X] in
theorem step_parent_star_tag {t σ} (s : StepAt (.factor t) σ C B) : ParentStarTag t B σ := by
  let F := factorOfCongruence X σ
  have eqn : F.kernel = σ := congruence_ext_rel (factor_kernel_iff σ)
  exact ⟨F.step_matches (eqn.symm ▸ s),(dividing_tag_star s).2⟩

omit [Nonempty X] in
theorem single_multi_step {t} (s : Step (.factor t) C B) : MultiStep t C B :=
  multi_of_weak_family (fun _ : Unit => C) (fun _ => Or.inr s)
    (fun _ => ⟨fun h => ⟨s.choose_spec.1.subset h,fun _ => h⟩,fun h => h.2 ()⟩)

/-- Saturate each component pin by its own dividing congruence, then take
their common box together with the second strong parent. The comparison
point lies in the resulting MT child, and restoring B recovers C. -/
theorem saturated_multi_comparison (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (multi : MultiStep t C B) {c y : X} (cc : c ∈ C.elts) (dy : y ∈ D.elts)
    (agree : StarTagAgreement t B c y) :
    ∃ P V : Subalg X, Strong P (Subalg.full X) ∧ MultiStep t V P ∧ y ∈ V.elts ∧
      B.elts ∩ D.elts ⊆ P.elts ∧ V.elts ⊆ D.elts ∧ B.elts ∩ V.elts ⊆ C.elts := by
  classical
  obtain ⟨n,U,steps,mem⟩ := multi
  choose σ st using steps
  let Q : Option (Fin n) → Subalg X := Option.elim' D (fun i => B.saturatedBy (σ i))
  let H : Option (Fin n) → Subalg X := Option.elim' D (fun i => (U i).saturatedBy (σ i))
  have rooted (i : Option (Fin n)) : Strong (Q i) (Subalg.full X) := by
    cases i with
    | none => exact dr
    | some i =>
      let F := factorOfCongruence X (σ i)
      let _ : Nonempty F.target := ⟨F.map c⟩
      exact strong_pull F.hom F.onto (forward_strong_root F.hom F.onto br)
  have box (i : Option (Fin n)) : MultiStep t (H i) (Q i) := by
    cases i with
    | none => exact MultiStep.refl _ _
    | some i =>
      exact single_multi_step (factor_saturate_strict (factorOfCongruence X (σ i)) (st i)
        (fun a b => (factor_kernel_iff _ a b).mp))
  have hy (i : Option (Fin n)) : y ∈ (H i).elts := by
    cases i with
    | none => exact dy
    | some i => exact (mem_saturatedBy _ _ _).mpr ⟨c,((mem c).mp cc).2 i,
        (σ i).symm (agree _ (step_parent_star_tag (st i)))⟩
  have idh : X.Hom X id := fun _ _ => rfl
  obtain ⟨old,root,edge⟩ := subdirect_multi_box (f := fun _ : Option (Fin n) => id)
    (fun _ => idh) (fun _ => Function.surjective_id) rooted box ⟨y,hy⟩
  refine ⟨_,_,root,edge,hy,?_,fun _ h => h none,?_⟩
  · rintro x ⟨bx,dx⟩ i; cases i with
    | none => exact dx
    | some i => exact subset_saturatedBy B (σ i) bx
  · rintro x ⟨bx,hx⟩
    refine (mem x).mpr ⟨bx,fun i => ?_⟩
    obtain ⟨z,uz,xz⟩ := (mem_saturatedBy _ (σ i) x).mp (hx (some i))
    exact factor_pin_stable (st i) bx uz xz

end ZhukCSP.Simplified

