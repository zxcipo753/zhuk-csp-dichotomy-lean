import ZhukCSP.MaximalSeparatingTags

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

theorem local_s_meets_parent (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    (hit : (B.elts ∩ D.elts).Nonempty) (edge : Step (.localStep .strong) C B) :
    (C.elts ∩ D.elts).Nonempty := by
  obtain ⟨_,_,_,U,inc,live,ba,cen⟩ := edge
  let G := Subtype.val '' U
  have pre : (Subtype.val ⁻¹' G : Set B.alg) = U :=
    Set.preimage_image_eq _ Subtype.val_injective
  obtain ⟨u,hu⟩ := live
  obtain ⟨v,dv,bv,gv⟩ := simultaneous_mixed_intersection br dr hit G
    (show BothIn G B from ⟨pre.symm ▸ ba,pre.symm ▸ cen⟩)
    ⟨u.val,u.property,u,hu,rfl⟩
  exact ⟨v,inc ((Set.ext_iff.mp pre (⟨v,bv⟩ : B.alg)).mp gv),dv⟩

/-- For a single dividing pin the maximal-separator projection cannot collapse
or fall into the S alternative. This uses 78(s) without any freeness assumption
on the image of the parent. -/
theorem separated_single_pin_image (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t σ} (edge : StepAt (.factor t) σ C B)
    (hit : (B.elts ∩ D.elts).Nonempty) (avoid : ∀ x ∈ C.elts, ∀ y ∈ D.elts, ¬ F.kernel.r x y) :
    Step (.factor t) (C.image F.hom) (B.image F.hom) := by
  obtain ⟨z,bz,dz⟩ := hit
  let _ : Nonempty F.target := ⟨F.map z⟩
  have meet : ((B.image F.hom).elts ∩ (D.image F.hom).elts).Nonempty := ⟨F.map z,⟨z,bz,rfl⟩,z,dz,rfl⟩
  have miss : ¬ ((C.image F.hom).elts ∩ (D.image F.hom).elts).Nonempty := by
    rintro ⟨_,⟨x,cx,ex⟩,y,dy,ey⟩; exact avoid x cx y dy (ex.trans ey.symm)
  rcases typed_forward_step br F.hom F.onto edge with same | localEdge | typed
  · exact (miss (same.symm ▸ meet)).elim
  · exact (miss (local_s_meets_parent (forward_strong_root F.hom F.onto br)
      (forward_strong_root F.hom F.onto dr) meet localEdge)).elim
  exact typed

omit [Nonempty X] in
/-- A finite (or infinite) intersection of strict congruence extensions contains
the star. Hence a member omitting an off-kernel star pair must equal the kernel. -/
theorem tag_of_irreducible_separator {t} (σ : Congruence (algebra X)) (irr : IrreducibleCongruence σ)
    (tags : ∀ a b, ¬ σ.r a b → ∃ τ, ParentStarTag t B τ ∧ (∀ x y, σ.r x y → τ.r x y) ∧ ¬ τ.r a b) :
    ParentStarTag t B σ := by
  classical
  obtain ⟨a,b,star,off⟩ := irr
  obtain ⟨τ,tag,above,miss⟩ := tags a b off
  have back (c d) (cd : τ.r c d) : σ.r c d := by
    by_contra ne
    exact miss (star τ.r ⟨τ.compat,fun xa yb xy =>
      τ.trans (τ.symm (above _ _ xa)) (τ.trans xy (above _ _ yb)),above,⟨c,d,cd,ne⟩⟩)
  exact congruence_ext_rel (fun c d => ⟨back c d,above c d⟩) ▸ tag

/-- An irreducible maximal separator has the pin type and its star covers
the full parent square for a single pin, or an MT box surviving as MT. -/
theorem irreducible_maximal_separator (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) (irr : IrreducibleCongruence F.kernel)
    (step : Step (.factor t) C B ∨ MultiStep t (C.image F.hom) (B.image F.hom)) :
    ParentStarTag t B F.kernel := by
  apply tag_of_irreducible_separator _ irr
  have projected : MultiStep t (C.image F.hom) (B.image F.hom) := by
    rcases step with ⟨σ,st⟩ | h
    · exact single_multi_step (separated_single_pin_image F br dr st hit sep.1)
    · exact h
  exact fun _ _ h => maximal_separator_tag F br dr projected hit sep h

end ZhukCSP.Simplified

