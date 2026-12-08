import ZhukCSP.RigidDividingFactors
import ZhukCSP.RelativePinObstructions

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m}

theorem congruence_ext_rel {M : Alg S A} {α β : Congruence M} (h : ∀ a b, α.r a b ↔ β.r a b) : α = β := by
  obtain ⟨α,_⟩ := α; obtain ⟨β,_⟩ := β; cases Setoid.ext h; rfl

/-- Transport all star classes and their common difference relation through
an algebra isomorphism. The prime remains uniform across the classes. -/
theorem linear_of_isomorphism (e : Y ≃ X) (hom : Y.Hom X e) (lin : LinearEquality X) : LinearEquality Y := by
  have eqn : (equalityCongruence (algebra X)).pull hom = equalityCongruence (algebra Y) :=
    congruence_ext_rel (fun _ _ => e.injective.eq_iff)
  obtain ⟨irr,δ,star,p,hp,R,cl,sup,charts⟩ := lin
  let φ := δ.pull hom
  have bound (a b : Y) : φ.r a b ↔ congruenceStar (equalityCongruence (algebra Y)) a b := by
    rw [← eqn,star_pull_iff hom e.surjective]; exact star _ _
  refine ⟨eqn ▸ (irreducible_pull_iff hom e.surjective _).mpr irr,φ,bound,p,hp,
    (fun a b c d => R (e a) (e b) (e c) (e d)),?_,fun _ _ _ _ r => sup _ _ _ _ r,?_⟩
  · intro a b c d h
    simpa only [show ∀ z, e (Y.op z) = X.op (e ∘ z) from hom ()] using cl (e ∘ a) (e ∘ b) (e ∘ c) (e ∘ d) h
  · intro a; obtain ⟨n,chart,law⟩ := charts (e a)
    let cls : {x : Y // φ.r a x} ≃ {x : X // δ.r (e a) x} := e.subtypeEquiv (fun _ => Iff.rfl)
    exact ⟨n,cls.trans chart,fun x y z t => law (cls x) (cls y) (cls z) (cls t)⟩

/-- The joint image of two quotient maps having the same kernel is the
graph of a bijective algebra homomorphism. -/
theorem Factor.iso_of_kernel (F G : Factor X) (same : ∀ a b, F.kernel.r a b ↔ G.kernel.r a b) :
    ∃ e : F.target ≃ G.target, F.target.Hom G.target e ∧ ∀ x, e (F.map x) = G.map x := by
  let H := G.descend F.hom F.onto (fun a b => (same a b).mp)
  have square (x) : H.map (F.map x) = G.map x := G.descend_map F.hom F.onto _ x
  have inj : Function.Injective H.map := by
    intro a b h
    obtain ⟨x,rfl⟩ := F.onto a; obtain ⟨y,rfl⟩ := F.onto b
    exact (same x y).mpr ((square x).symm.trans (h.trans (square y)))
  exact ⟨Equiv.ofBijective H.map ⟨inj,H.onto⟩,H.hom,square⟩

theorem Factor.linear_iff_of_kernel (F G : Factor X) (same : ∀ a b, F.kernel.r a b ↔ G.kernel.r a b) :
    LinearEquality F.target ↔ LinearEquality G.target := by
  obtain ⟨e,he,_⟩ := F.iso_of_kernel G same
  obtain ⟨d,hd,_⟩ := G.iso_of_kernel F (fun a b => (same a b).symm)
  exact ⟨linear_of_isomorphism d hd,linear_of_isomorphism e he⟩

/-- When the two fibres are disjoint, the common parent from Lemma 89
supplies the off-diagonal star pair needed to compare a rigid kernel globally. -/
theorem rigid_disjoint_factors [Nonempty X] {P U V : Subalg X} (root : Strong P (Subalg.full X))
    {σ τ t u} (a : StepAt (.factor t) σ U P) (b : StepAt (.factor u) τ V P)
    (dis : ¬ (U.elts ∩ V.elts).Nonempty) (rig : RigidDiagonal σ) : ∀ x y, σ.r x y ↔ τ.r x y := by
  obtain ⟨agree,diff⟩ := disjoint_factor_agreement root.tagged.some a b dis
  have idhom : X.Hom X id := fun _ _ => rfl
  obtain ⟨H,diag⟩ := span_kernel_bridge idhom idhom Function.surjective_id Function.surjective_id σ τ _ agree diff
  obtain ⟨x,ux⟩ := U.live; obtain ⟨y,vy⟩ := V.live
  obtain ⟨irr,star⟩ := dividing_tag_star b
  exact rigid_adjacent_agree rig irr ⟨H,fun d => (diag d d).mpr ⟨d,σ.refl _,τ.refl _⟩⟩
    ⟨x,y,star x (a.1.subset ux) y (b.1.subset vy),fun e => dis ⟨y,factor_pin_stable a (b.1.subset vy) ux (σ.symm e),vy⟩⟩

end ZhukCSP.Simplified

