import ZhukCSP.RelativePinObstructions

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B P C C' U U' : Subalg X}

omit [Nonempty X] in
theorem same_dividing_pin {t σ} (s : StepAt (.factor t) σ C B)
    {x y : X} (hx : x ∈ C.elts) (hy : y ∈ C.elts) : σ.r x y := by
  obtain ⟨_,F,ker,_,_,_,q,cls⟩ := s
  exact (ker _ _).mpr (((Set.ext_iff.mp cls _).mp hx).2.trans ((Set.ext_iff.mp cls _).mp hy).2.symm)

/-- Corollary 80. Three occupied intersections between two pairs of
parallel pins force the fourth on independently chosen strong parents. -/
theorem dividing_pin_fourth_corner (b : Strong B (Subalg.full X)) (p : Strong P (Subalg.full X))
    {σ τ t t' u u'} (s : StepAt (.factor t) σ C B) (s' : StepAt (.factor t') σ C' B)
    (d : StepAt (.factor u) τ U P) (d' : StepAt (.factor u') τ U' P)
    (left : (C'.elts ∩ U.elts).Nonempty) (right : (C.elts ∩ U'.elts).Nonempty)
    (middle : (C'.elts ∩ U'.elts).Nonempty) : (C.elts ∩ U.elts).Nonempty := by
  classical
  by_contra miss
  obtain ⟨x,cx,ux⟩ := left; obtain ⟨y,cy,uy⟩ := right; obtain ⟨z,cz,uz⟩ := middle
  let M := B.meet P ⟨x,s'.1.subset cx,d.1.subset ux⟩
  have mr : Strong M (Subalg.full X) := strong_meet_root b p _
  have mx : x ∈ M.elts := ⟨s'.1.subset cx,d.1.subset ux⟩
  have my : y ∈ M.elts := ⟨s.1.subset cy,d'.1.subset uy⟩
  have mz : z ∈ M.elts := ⟨s'.1.subset cz,d'.1.subset uz⟩
  have hx : x ∉ C.elts := fun h => miss ⟨x,h,ux⟩
  have hy : y ∉ U.elts := fun h => miss ⟨y,cy,h⟩
  let H := mr.tagged.some
  have a := strict_pin_trace mr b (fun _ h => h.1) s ⟨y,my,cy⟩ ⟨x,mx,hx⟩
  have v := strict_pin_trace mr p (fun _ h => h.2) d ⟨x,mx,ux⟩ ⟨y,my,hy⟩
  have agree := (disjoint_factor_agreement H a v (fun ⟨k,h,g⟩ => miss ⟨k,h.2,g.2⟩)).1
  have xz := (agree x z (H.fixed _ _ mx mz)).mp (same_dividing_pin s' cx cz)
  exact hy (factor_pin_stable d my.2 ux (τ.symm (τ.trans xz (same_dividing_pin d' uz uy))))

end ZhukCSP.Simplified

