import ZhukCSP.RectangularStrongParents
import ZhukCSP.ThreeCopy

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y] {R : X → Y → Prop}
    {B C : Subalg X} {P Q : Subalg Y}

/-- A sequence of dividing pins against an independent strong parent. -/
theorem rectangular_factor_path (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) (p : Strong P (Subalg.full Y)) {t} (path : FactorPath t C B)
    (hit : ∃ x ∈ B.elts, ∃ y ∈ P.elts, R x y) (hull : ∃ x ∈ C.elts, ∃ y ∈ P.elts, RectHull R x y) :
    ∃ x ∈ C.elts, ∃ y ∈ P.elts, R x y := by
  induction path with
  | refl => exact hit
  | cons edge prev ih =>
    obtain ⟨σ,s⟩ := edge; obtain ⟨x,cx,y,py,xy⟩ := hull
    exact rectangular_pin_parent cl sd (prev.strong.trans b) s p (ih b hit ⟨x,s.1.subset cx,y,py,xy⟩) ⟨x,cx,y,py,xy⟩

/-- Lemma 24. Rectangular closure creates no new feasible two-sided MT
box with an occupied parent box. The dividing types may differ on the two sides. -/
theorem rectangular_multi_box (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) (p : Strong P (Subalg.full Y)) {t u}
    (left : MultiStep t C B) (right : MultiStep u Q P) (hit : ∃ x ∈ B.elts, ∃ y ∈ P.elts, R x y) :
    (∃ x ∈ C.elts, ∃ y ∈ Q.elts, RectHull R x y) ↔ ∃ x ∈ C.elts, ∃ y ∈ Q.elts, R x y := by
  refine ⟨fun ⟨x,cx,y,qy,xy⟩ => ?_,fun ⟨x,cx,y,qy,xy⟩ => ⟨x,cx,y,qy,rectHull_of_row xy⟩⟩
  have l := multi_factor_path b left; have r := multi_factor_path p right
  obtain ⟨a,ca,d,pd,ad⟩ := rectangular_factor_path cl sd b p l hit ⟨x,cx,y,r.strong.subset qy,xy⟩
  have rev : Compatible (algebra Y) (algebra X) (fun y x => R x y) := fun s a b h => cl s b a h
  obtain ⟨d',qd,a',ca',row⟩ := rectangular_factor_path rev ⟨sd.2,sd.1⟩ p (l.strong.trans b) r
    ⟨d,pd,a,ca,ad⟩ ⟨y,qy,x,cx,rectHull_flip xy⟩
  exact ⟨a',ca',d',qd,row⟩

/-- The binary cut of a crucial row is rectangular as soon as its two MT
boxes are expressed on the respective tuple projections. Here cruciality
uses each strict compatible enlargement and an actual tuple inside the box. -/
theorem crucial_rectangular_cut (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) (p : Strong P (Subalg.full Y)) {t u}
    (left : MultiStep t C B) (right : MultiStep u Q P) (hit : ∃ x ∈ B.elts, ∃ y ∈ P.elts, R x y)
    (miss : ¬ ∃ x ∈ C.elts, ∃ y ∈ Q.elts, R x y)
    (crucial : ∀ S, Compatible (algebra X) (algebra Y) S → (∀ x y, R x y → S x y) →
      (∃ x y, S x y ∧ ¬ R x y) → ∃ x ∈ C.elts, ∃ y ∈ Q.elts, S x y) : RectangularAt R := by
  by_contra failed
  obtain ⟨a,c,three,out⟩ := threeCopy_strict_iff.mpr failed
  obtain ⟨w,z,az,wz,wc⟩ := three
  have extra := rectHull_rectangular R (rectHull_of_row az) (rectHull_of_row wz) (rectHull_of_row wc)
  exact miss ((rectangular_multi_box cl sd b p left right hit).mp
    (crucial _ (rectHull_compatible cl sd) (fun _ _ => rectHull_of_row) ⟨a,c,extra,out⟩))

end ZhukCSP.Simplified

