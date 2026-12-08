import ZhukCSP.ForwardDividingSteps

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] {C B P : Subalg X} {f : X → Y}

/-- The forward alternatives of Lemma 14(ft) with the untyped dividing
relation D. A noncollapsed dividing branch also records relative saturation. -/
theorem forward_dividing (hist : Strong B (Subalg.full X)) (hom : X.Hom Y f) (onto : Function.Surjective f)
    {t σ} (edge : StepAt (.factor t) σ C B) :
    C.image hom = B.image hom ∨ Step (.localStep .strong) (C.image hom) (B.image hom) ∨
    (Step (.factor .dividing) (C.image hom) (B.image hom) ∧
      ∀ x ∈ B.elts, ∀ y ∈ B.elts, f x = f y → σ.r x y) := by
  classical
  obtain ⟨proper,F,ker,_,star,free,q,cls⟩ := edge
  by_cases pairs : LabelPairs (kernelCongruence hom).r B F
  · exact (linked_fibre_image hom F free q cls pairs).imp_right Or.inl
  obtain ⟨G,typed,_,agree⟩ := nonlinked_fibre_image hist hom onto F free star cls proper pairs
  exact Or.inr (Or.inr ⟨⟨G.kernel,typed⟩,fun x bx y by' e => (ker x y).mpr
    ((agree x bx y by').mpr (congrArg G.map e))⟩)

/-- Forward images of all mixed segments whose starting parent is strong. -/
theorem forward_strong_segment (hom : X.Hom Y f) (onto : Function.Surjective f)
    (base : Strong P (Subalg.full X)) (path : Strong B P) : Strong (B.image hom) (P.image hom) := by
  induction path with
  | refl => exact .refl _
  | @cons C E B T edge earlier ih =>
    have prev := ih base
    cases T with
    | localStep t =>
      rcases local_step_image hom edge with eqn | st
      · exact eqn.symm ▸ prev
      · exact .cons st prev
    | factor t =>
      obtain ⟨σ,st⟩ := edge
      rcases forward_dividing (earlier.trans base) hom onto st with eqn | loc | ⟨div,_⟩
      · exact eqn.symm ▸ prev
      · exact .cons loc prev
      · exact .cons div prev

/-- The forward quotient and saturation assertions 15(f) and 17(f) for strong parents. -/
theorem quotient_strong_segment (F : Factor X) (base : Strong B (Subalg.full X)) (p : Strong C B) :
    Strong (C.image F.hom) (B.image F.hom) ∧ Strong (C.saturate F) (B.saturate F) := by
  have img := forward_strong_segment F.hom F.onto base p
  exact ⟨img,strong_pull F.hom F.onto img⟩

theorem full_image_subalg [Nonempty Y] (hom : X.Hom Y f) (onto : Function.Surjective f) :
    (Subalg.full X).image hom = Subalg.full Y := by
  apply Subalg.ext; ext y; exact ⟨fun _ => trivial,fun _ => by obtain ⟨x,rfl⟩ := onto y; exact ⟨x,trivial,rfl⟩⟩

theorem forward_strong_root [Nonempty Y] (hom : X.Hom Y f) (onto : Function.Surjective f)
    (p : Strong B (Subalg.full X)) : Strong (B.image hom) (Subalg.full Y) := by
  have path := forward_strong_segment hom onto (.refl _) p
  rw [full_image_subalg hom onto] at path; exact path

/-- The saturation equivalence of 16(f), for rooted parents. -/
theorem quotient_strong_iff (F : Factor X) [Nonempty F.target]
    (base : Strong (B.image F.hom) (Subalg.full F.target)) :
    Strong (C.image F.hom) (B.image F.hom) ↔ Strong (C.saturate F) (B.saturate F) := by
  refine ⟨strong_pull F.hom F.onto,fun p => ?_⟩
  have par : Strong (B.saturate F) (Subalg.full X) := strong_pull F.hom F.onto base
  have img := forward_strong_segment F.hom F.onto par p
  change Strong (((C.image F.hom).preimage F.hom F.onto).image F.hom)
    (((B.image F.hom).preimage F.hom F.onto).image F.hom) at img
  simpa only [image_preimage_subalg] using img

end ZhukCSP.Simplified

