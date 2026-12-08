import ZhukCSP.AdjacentDividingTypes
import ZhukCSP.MultiFactorImages

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] {f : X → Y} {C B : Subalg X}

/-- Lemma 94 with the exact type of the replacement divisor. A parent
point outside the selected fibre supplies the same off-kernel pair in both
stars, so the bridge compares the types on the entire quotient algebras. -/
theorem typed_dividing_image (base : Strong B (Subalg.full X)) (hom : X.Hom Y f)
    (onto : Function.Surjective f) {t σ} (st : StepAt (.factor t) σ C B) :
    C.image hom = B.image hom ∨ Step (.localStep .strong) (C.image hom) (B.image hom) ∨
    (Step (.factor t) (C.image hom) (B.image hom) ∧
      ∀ x ∈ B.elts, ∀ y ∈ B.elts, f x = f y → σ.r x y) := by
  classical
  obtain ⟨strict,F,k,ty,star,free,q,cls⟩ := st
  by_cases hit : LabelPairs (kernelCongruence hom).r B F
  · exact (linked_fibre_image hom F free q cls hit).imp_right Or.inl
  obtain ⟨G,edge,adj,agree⟩ := nonlinked_fibre_image base hom onto F free star cls strict hit
  let L := G.precomp hom onto
  obtain ⟨irr,bd⟩ := dividing_tag_star edge
  obtain ⟨a,ca⟩ := C.live
  obtain ⟨_,b,bb,nb⟩ := Set.ssubset_iff_exists.mp strict
  have ba := strict.subset ca
  have off : F.map a ≠ F.map b := fun e => nb ((Set.ext_iff.mp cls b).mpr
    ⟨bb,e.symm.trans ((Set.ext_iff.mp cls a).mp ca).2⟩)
  have gstar := (star_pull_iff hom onto G.kernel a b).mpr (bd _ ⟨a,ba,rfl⟩ _ ⟨b,bb,rfl⟩)
  have lin := adjacent_factor_linearity F L (F.irreducible_iff.mpr ty.1)
    ((irreducible_pull_iff hom onto _).mpr irr) adj ⟨a,b,(F.star_iff a b).mpr (star a ba b bb),gstar,off,
      fun h => off ((agree a ba b bb).mpr h)⟩
  refine Or.inr (Or.inr ⟨⟨G.kernel,retag_dividing_step G edge (DividingType.transfer ty (G.irreducible_iff.mp irr) lin)⟩,?_⟩)
  exact fun x bx y by' e => (k x y).mpr ((agree x bx y by').mpr (congrArg G.map e))

/-- All types in 14(ft), including nonsaturated maps on proper parents. -/
theorem typed_forward_step (base : Strong B (Subalg.full X)) (hom : X.Hom Y f) (onto : Function.Surjective f)
    {T σ} (s : StepAt T σ C B) : C.image hom = B.image hom ∨
    Step (.localStep .strong) (C.image hom) (B.image hom) ∨ Step T (C.image hom) (B.image hom) := by
  cases T with
  | localStep _ => exact (local_step_image hom ⟨σ,s⟩).imp_right Or.inr
  | factor _ => exact (typed_dividing_image base hom onto s).imp_right (Or.imp_right And.left)

theorem typed_fibre_transport (hom : X.Hom Y f) (onto : Function.Surjective f) (t : DividingType) :
    FibreTransport hom t t := by
  intro B C σ base free st
  rcases typed_dividing_image base hom onto st with e | s | ⟨step,sat⟩
  · exact Or.inl e
  · exact (no_s_step_of_sfree free s).elim
  exact Or.inr ⟨step,fun x bx y cy e => factor_pin_stable st bx cy (sat _ bx _ (st.1.subset cy) e)⟩

/-- The complete typed assertion of 14(fm). -/
theorem typed_multi_image (hom : X.Hom Y f) (onto : Function.Surjective f)
    (base : Strong B (Subalg.full X)) (free : SFree (B.image hom).alg) {t} (st : MultiStep t C B) :
    MultiStep t (C.image hom) (B.image hom) :=
  multi_image_of_transport hom (typed_fibre_transport hom onto t) base free st

end ZhukCSP.Simplified

