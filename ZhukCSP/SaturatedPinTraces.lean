import ZhukCSP.RelativePinObstructions

namespace ZhukCSP.Simplified

variable {W X : StrategyCarrier m} [Nonempty W] [Nonempty X] {f : W → X}
    {U B V Q E : Subalg W}

omit [Nonempty X] in
/-- A local and a dividing pin cannot become disjoint inside an independently
chosen strong subalgebra if both single deletions still have a witness there. -/
theorem local_factor_inside (v : Strong V (Subalg.full W)) (b : Strong B (Subalg.full W))
    (e : Strong E (Subalg.full W)) {s t σ τ} (pin : StepAt (.factor s) σ U B) (cut : StepAt (.localStep t) τ Q E)
    (left : ∃ x ∈ V.elts, x ∈ U.elts ∧ x ∈ E.elts) (right : ∃ x ∈ V.elts, x ∈ B.elts ∧ x ∈ Q.elts) :
    ∃ x ∈ V.elts, x ∈ U.elts ∧ x ∈ Q.elts := by
  obtain ⟨a,va,ua,ea⟩ := left; obtain ⟨c,vc,bc,qc⟩ := right
  let L := V.meet B ⟨a,va,pin.1.subset ua⟩
  let P := L.meet E ⟨a,⟨va,pin.1.subset ua⟩,ea⟩
  have root : Strong P (Subalg.full W) := strong_meet_root (strong_meet_root v b _) e _
  have inP : a ∈ P.elts := ⟨⟨va,pin.1.subset ua⟩,ea⟩
  have inQ : c ∈ P.elts := ⟨⟨vc,bc⟩,cut.1.subset qc⟩
  by_contra miss
  have l := strict_pin_trace root b (fun _ h => h.1.2) pin ⟨a,inP,ua⟩ ⟨c,inQ,fun h => miss ⟨c,vc,h,qc⟩⟩
  have r := strict_pin_trace root e (fun _ h => h.2) cut ⟨c,inQ,qc⟩ ⟨a,inP,fun h => miss ⟨a,va,ua,h⟩⟩
  obtain ⟨x,⟨px,qx⟩,_,ux⟩ := local_pin_meets_factor r l
  exact miss ⟨x,px.1.1,ux,qx⟩

/-- Restore every restriction in one coordinate history to a pair of occupied
pins. A dividing edge fixes the first pin's label on that coordinate. At a
local edge the other pin can be an arbitrary rooted strong parent. -/
theorem restore_fixed_pin_history (hom : W.Hom X f) (onto : Function.Surjective f)
    (v : Strong V (Subalg.full W)) (b : Strong B (Subalg.full W)) {t σ} (pin : StepAt (.factor t) σ U B)
    {D : Subalg X} (p : TaggedHistory (Subalg.full X) D)
    (fixed : ∀ x ∈ U.elts, ∀ y ∈ U.elts, p.kernel.r (f x) (f y))
    (live : (U.elts ∩ V.elts).Nonempty) (left : ∃ x ∈ U.elts, f x ∈ D.elts)
    (right : ∃ x ∈ V.elts, x ∈ B.elts ∧ f x ∈ D.elts) :
    ∃ x ∈ V.elts, x ∈ U.elts ∧ f x ∈ D.elts := by
  obtain ⟨a,au,ad⟩ := left; obtain ⟨c,cv,cb,cd⟩ := right
  induction p with
  | root => obtain ⟨x,ux,vx⟩ := live; exact ⟨x,vx,ux,trivial⟩
  | @next E D T τ past step ih =>
    obtain ⟨x,vx,ux,ex⟩ := ih (fun x hx y hy => (fixed x hx y hy).1) (step.1.subset ad) (step.1.subset cd)
    cases T with
    | factor s => exact ⟨x,vx,ux,factor_pin_stable step ex ad (fixed x ux a au).2⟩
    | localStep l =>
      exact local_factor_inside v b (strong_pull hom onto past.strong) pin
        (stepAt_pull hom onto step) ⟨x,vx,ux,ex⟩ ⟨c,cv,cb,cd⟩

end ZhukCSP.Simplified

