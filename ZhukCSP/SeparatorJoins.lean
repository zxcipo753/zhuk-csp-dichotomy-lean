import ZhukCSP.MaximalSeparatingTags
import ZhukCSP.RectangularMultiRestrictions
import ZhukCSP.DividingCongruenceJoins

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

omit [Nonempty X] in
/-- Rectangular completion of the composite of two congruences is their join. -/
theorem rectHull_composite_iff (η σ : Congruence (algebra X)) (a b : X) :
    RectHull (congruenceComposite η σ) a b ↔ (joinCongruence η σ).r a b := by
  let h := composite_refl η σ
  let sd : Subdirect (congruenceComposite η σ) := ⟨fun x => ⟨x,h x⟩,fun x => ⟨x,h x⟩⟩
  refine ⟨fun r => rectHull_link (composite_closed η σ) sd (fun _ _ => id) r (h b),?_⟩
  exact fun ab => (rectHull_iff_link (composite_closed η σ) sd a b).mpr ⟨b,ab,h b⟩

/-- If the composite with a separator misses the child box, its join still
misses the box. The parent intersection supplies the occupied box in Lemma 24. -/
theorem maximal_separator_contains (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    {σ : Congruence (algebra X)} (sep : MaximalSeparator C D σ) (η : Congruence (algebra X))
    (avoid : ∀ c ∈ C.elts, ∀ d ∈ D.elts, ¬ congruenceComposite η σ c d) :
    ∀ a b, η.r a b → σ.r a b := by
  obtain ⟨z,bz,dz⟩ := hit
  let h := composite_refl η σ
  let sd : Subdirect (congruenceComposite η σ) := ⟨fun x => ⟨x,h x⟩,fun x => ⟨x,h x⟩⟩
  have dis (x) (cx : x ∈ C.elts) (y) (dy : y ∈ D.elts) (xy : (joinCongruence η σ).r x y) : False := by
    obtain ⟨c,cc,d,dd,cd⟩ := (rectangular_multi_box (composite_closed η σ) sd br dr st
      (MultiStep.refl .dividing D) ⟨z,bz,z,dz,h z⟩).mp ⟨x,cx,y,dy,(rectHull_composite_iff η σ x y).mpr xy⟩
    exact avoid c cc d dd cd
  exact fun a b e => sep.2 _ (fun _ _ => join_right η σ) dis a b (join_left η σ e)

/-- Agreement on all global parent tags refines every maximal separator.
The second parent is first saturated by the separator, so the composable
middle point need not belong to the original parent. -/
theorem parent_tags_refine_separator (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    {σ : Congruence (algebra X)} (sep : MaximalSeparator C D σ) :
    ∀ a b, StarTagAgreement t B a b → σ.r a b := by
  let F := factorOfCongruence X σ
  let _ : Nonempty F.target := Nonempty.map F.map inferInstance
  have root : Strong (D.saturatedBy σ) (Subalg.full X) :=
    strong_pull F.hom F.onto (forward_strong_root F.hom F.onto dr)
  have meet : (B.elts ∩ (D.saturatedBy σ).elts).Nonempty :=
    hit.mono (fun _ h => ⟨h.1,subset_saturatedBy D σ h.2⟩)
  have miss : ¬ (C.elts ∩ (D.saturatedBy σ).elts).Nonempty := by
    rintro ⟨x,cx,dx⟩
    obtain ⟨d,dd,xd⟩ := (mem_saturatedBy D σ x).mp dx
    exact sep.1 x cx d dd xd
  apply maximal_separator_contains br dr st hit sep (parentTagKernel t B)
  rintro c cc d dd ⟨x,cx,xd⟩
  exact multi_separated_by_star_tags br root st meet miss c cc x ((mem_saturatedBy D σ x).mpr ⟨d,dd,xd⟩) cx

end ZhukCSP.Simplified
