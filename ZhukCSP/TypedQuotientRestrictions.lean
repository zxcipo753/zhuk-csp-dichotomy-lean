import ZhukCSP.TypedFactorImages

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] {C B : Subalg X} {f : X → Y}

/-- Corollaries 15(t,m) and 17(t) for any quotient map. The local
alternative uses the simultaneous binary absorber and center. -/
theorem quotient_step_alternatives (F : Factor X) (b : Strong B (Subalg.full X)) {T σ} (e : StepAt T σ C B) :
    C.saturate F = B.saturate F ∨ Step (.localStep .strong) (C.saturate F) (B.saturate F) ∨
      Step T (C.saturate F) (B.saturate F) := by
  rcases typed_forward_step b F.hom F.onto e with same | ⟨τ,loc⟩ | ⟨τ,st⟩
  · exact Or.inl (congrArg (fun A : Subalg F.target => A.preimage F.hom F.onto) same)
  · exact Or.inr (Or.inl ⟨_,stepAt_pull F.hom F.onto loc⟩)
  · exact Or.inr (Or.inr ⟨_,stepAt_pull F.hom F.onto st⟩)

theorem quotient_multi_restriction (F : Factor X) (b : Strong B (Subalg.full X)) {t}
    (e : MultiStep t C B) (free : SFree (B.image F.hom).alg) :
    MultiStep t (C.image F.hom) (B.image F.hom) ∧ MultiStep t (C.saturate F) (B.saturate F) := by
  have image := typed_multi_image F.hom F.onto b free e
  exact ⟨image,multi_pull F.hom F.onto image⟩

/-- On fully saturated parents and children, the linked branch is impossible
for a strict dividing step. All labels related to the chosen one would have
to belong to that same pin. Thus 16(t) descends the exact dividing type. -/
theorem dividing_preimage_iff (hom : X.Hom Y f) (onto : Function.Surjective f) {P U : Subalg Y}
    (root : Strong (P.preimage hom onto) (Subalg.full X)) {t} :
    Step (.factor t) (U.preimage hom onto) (P.preimage hom onto) ↔ Step (.factor t) U P := by
  refine ⟨?_,fun ⟨σ,s⟩ => ⟨_,stepAt_pull hom onto s⟩⟩
  rintro ⟨σ,s⟩
  obtain ⟨strict,F,ker,ty,star,free,q,cls⟩ := s
  let B := P.preimage hom onto; let C := U.preimage hom onto
  obtain ⟨a,ca⟩ := C.live
  have ba := strict.subset ca
  obtain ⟨_,b,bb,out⟩ := Set.ssubset_iff_exists.mp strict
  have nb : ¬ LabelPairs (kernelCongruence hom).r B F := by
    intro all
    obtain ⟨x,bx,y,by',ex,ey,xy⟩ := all ⟨F.map a,a,ba,rfl⟩ ⟨F.map b,b,bb,rfl⟩
    have cx := (Set.ext_iff.mp cls x).mpr ⟨bx,ex.trans ((Set.ext_iff.mp cls a).mp ca).2⟩
    have cy : y ∈ C.elts := (congrArg (· ∈ U.elts) (show f x=f y from xy)).mp cx
    exact out ((Set.ext_iff.mp cls b).mpr ⟨bb,ey.symm.trans ((Set.ext_iff.mp cls y).mp cy).2⟩)
  obtain ⟨G,st,adj,agree⟩ := nonlinked_fibre_image root hom onto F free star cls strict nb
  let L := G.precomp hom onto
  obtain ⟨irr,bd⟩ := dividing_tag_star st
  have off : F.map a ≠ F.map b := fun e => out ((Set.ext_iff.mp cls b).mpr
    ⟨bb,e.symm.trans ((Set.ext_iff.mp cls a).mp ca).2⟩)
  have lin := adjacent_factor_linearity F L (F.irreducible_iff.mpr ty.1)
    ((irreducible_pull_iff hom onto _).mpr irr) adj ⟨a,b,(F.star_iff ..).mpr (star a ba b bb),
    (star_pull_iff hom onto G.kernel a b).mpr (bd _ ⟨a,ba,rfl⟩ _ ⟨b,bb,rfl⟩),off,fun h => off ((agree a ba b bb).mpr h)⟩
  have ans : Step (.factor t) ((U.preimage hom onto).image hom) ((P.preimage hom onto).image hom) :=
    ⟨_,retag_dividing_step G st (DividingType.transfer ty (G.irreducible_iff.mp irr) lin)⟩
  simpa only [image_preimage_subalg] using ans

end ZhukCSP.Simplified

