import ZhukCSP.AffineBinaryTerms
import ZhukCSP.SeparatorJoins

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

omit [Nonempty X] in
/-- A linear parent tag identifies each binary recovery with its second
argument. Both points are evaluated on the original parent. -/
theorem linear_tag_recovery {σ : Congruence (algebra X)} (tag : ParentStarTag .linear B σ)
    (t : Term (oneOpSig (m+2)) (Fin 2)) (a b : B.alg) :
    σ.r (binaryRecovery B.alg.op t a b).val b.val := by
  let F := factorOfCongruence X σ
  let P := B.image F.hom
  let f (u : B.alg) : P.alg := ⟨F.map u.val,u.val,u.property,rfl⟩
  have hom : B.alg.Hom P.alg f := fun s u => Subtype.ext (F.hom s _)
  have bound (x) (px : x ∈ P.elts) (y) (py : y ∈ P.elts) :
      congruenceStar (equalityCongruence (algebra F.target)) x y := by
    obtain ⟨u,bu,rfl⟩ := px; obtain ⟨v,bv,rfl⟩ := py
    exact (quotient_star_iff σ u v).mp (tag.2 u bu v bv)
  exact Quotient.exact (congrArg Subtype.val ((hom_binaryRecovery hom t a b).trans
    (linear_block_recovery tag.1.2 P bound t (f a) (f b))))

/-- A maximal separator of an ML box has binary-absorption-free parent
image. The quotient need not preserve any particular list of linear pins. -/
theorem linear_separator_binaryFree (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) (st : MultiStep .linear C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) : BinaryFree (algebra (B.image F.hom).alg) := by
  let P := B.image F.hom
  let f (x : B.alg) : P.alg := ⟨F.map x.val,x.val,x.property,rfl⟩
  have hom : B.alg.Hom P.alg f := fun s u => Subtype.ext (F.hom s _)
  have onto : Function.Surjective f := by rintro ⟨_,x,bx,rfl⟩; exact ⟨⟨x,bx⟩,rfl⟩
  apply binaryFree_of_recovery
  intro t a b
  obtain ⟨u,rfl⟩ := onto a; obtain ⟨v,rfl⟩ := onto b
  rw [← hom_binaryRecovery hom]
  exact Subtype.ext (parent_tags_refine_separator br dr st hit sep _ _
    (fun _ tag => linear_tag_recovery tag t u v))

/-- Lemma 25 for every finite ML box on a strong parent. Each pair
outside the maximal separator is separated by a linear tag above it whose
star contains the entire original parent square. -/
theorem linear_maximal_separator_tag (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) (st : MultiStep .linear C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) {a b : X} (off : ¬ F.kernel.r a b) :
    ∃ τ, ParentStarTag .linear B τ ∧ (∀ x y, F.kernel.r x y → τ.r x y) ∧ ¬ τ.r a b := by
  have free : SFree (B.image F.hom).alg := fun U ne ba _ => linear_separator_binaryFree F br dr st hit sep U ba ne
  exact maximal_separator_tag F br dr (typed_multi_image F.hom F.onto br free st) hit sep off

theorem linear_maximal_separator_meet (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) (st : MultiStep .linear C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → Congruence (algebra X)),
      (∀ i, ParentStarTag .linear B (τ i)) ∧ ∀ x y, F.kernel.r x y ↔ ∀ i, (τ i).r x y :=
  maximal_separator_finite_meet F br dr st (fun U ne ba _ => linear_separator_binaryFree F br dr st hit sep U ba ne) hit sep

end ZhukCSP.Simplified
