import ZhukCSP.DividingHistoryFibres
import ZhukCSP.BinaryRectangularHull

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y] {R : X → Y → Prop}
    {B C : Subalg X} {P Q : Subalg Y}

/-- First half of Lemma 95. Saturating only the right coordinate suffices.
If the left labels fail to link, the history-kernel bound already puts the
given witness from the one-sided box in the required left fibre. -/
theorem rectangular_pin_saturation (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (p : TaggedHistory (Subalg.full X) B) {t σ} (s : StepAt (.factor t) σ C B)
    (qr : Strong Q (Subalg.full Y)) (φ : Congruence (algebra Y))
    (fixed : ∀ x ∈ Q.elts, ∀ y ∈ Q.elts, φ.r x y) (right : ∃ b ∈ B.elts, ∃ q ∈ Q.elts, R b q)
    (hull : ∃ c ∈ C.elts, ∃ q ∈ Q.elts, RectHull R c q) :
    ∃ a ∈ C.elts, ∃ y ∈ (Q.saturatedBy φ).elts, R a y := by
  classical
  let L (x : X) (y : Y) := ∃ z, R x z ∧ φ.r z y
  have inc (a b) (r : R a b) : L a b := ⟨b,r,φ.refl _⟩
  have cp : Compatible (algebra X) (algebra Y) L := by
    intro k x y h; choose z rz zy using h
    exact ⟨Y.op z,cl k _ _ rz,φ.compat k _ _ zy⟩
  have sub : Subdirect L := ⟨fun a => (sd.1 a).imp (fun b => inc a b),fun b => (sd.2 b).imp (fun a => inc a b)⟩
  let θ := linkedCongruence cp sub
  obtain ⟨a,ba,b,qb,row⟩ := right
  obtain ⟨c,hc,d,qd,rect⟩ := hull
  obtain ⟨proper,F,ker,_,star,free,v,cls⟩ := s
  by_cases all : LabelPairs θ.r B F
  · obtain ⟨q,hq,onto⟩ := strong_link_neighbor cp sub p.strong qr F free ⟨b,⟨a,ba,inc _ _ row⟩,qb⟩ all
    obtain ⟨x,bx,eqn,z,xz,zq⟩ := onto ⟨F.map c,c,proper.subset hc,rfl⟩
    exact ⟨x,(Set.ext_iff.mp cls x).mpr ⟨bx,eqn.trans ((Set.ext_iff.mp cls c).mp hc).2⟩,
      z,(mem_saturatedBy Q φ _).mpr ⟨q,hq,zq⟩,xz⟩
  · have link := rectHull_link cp sub inc rect (show L a d from ⟨b,row,fixed _ qb _ qd⟩)
    have eqn := parent_kernel_bound p F star free θ all c a link (p.fixed _ _ (proper.subset hc) ba)
    exact ⟨a,(Set.ext_iff.mp cls a).mpr ⟨ba,eqn.symm.trans ((Set.ext_iff.mp cls c).mp hc).2⟩,
      b,subset_saturatedBy Q φ qb,row⟩

/-- Lemma 95 for arbitrary dividing pins on two independently chosen
strong parents and the least rectangular closure of the original relation. -/
theorem rectangular_dividing_pins (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) (p : Strong P (Subalg.full Y)) {t u σ τ}
    (s : StepAt (.factor t) σ C B) (d : StepAt (.factor u) τ Q P)
    (left : ∃ x ∈ C.elts, ∃ y ∈ P.elts, R x y) (right : ∃ x ∈ B.elts, ∃ y ∈ Q.elts, R x y)
    (hull : ∃ x ∈ C.elts, ∃ y ∈ Q.elts, RectHull R x y) : ∃ x ∈ C.elts, ∃ y ∈ Q.elts, R x y := by
  let r := p.tagged.some
  let φ := (r.next d).kernel
  have qr : Strong Q (Subalg.full Y) := .cons ⟨τ,d⟩ p
  obtain ⟨x,cx,y,sy,xy⟩ := rectangular_pin_saturation cl sd b.tagged.some s qr φ
    (fun a ha b hb => (r.next d).fixed a b ha hb) right hull
  obtain ⟨dp,⟨τ',st⟩,fixed,restore⟩ := history_fibre_data r d
  let W := relationCarrier cl
  let f (w : W) := w.val.1; let g (w : W) := w.val.2
  have hf : W.Hom X f := fun _ _ => rfl; have hg : W.Hom Y g := fun _ _ => rfl
  have sf (a : X) : ∃ w, f w = a := by obtain ⟨j,e⟩ := sd.1 a; exact ⟨⟨(a,j),e⟩,rfl⟩
  have sg (j : Y) : ∃ w, g w = j := by obtain ⟨a,e⟩ := sd.2 j; exact ⟨⟨(a,j),e⟩,rfl⟩
  let w : W := ⟨(x,y),xy⟩
  let _ : Nonempty W := ⟨w⟩
  obtain ⟨a,ca,l,pl,al⟩ := left; obtain ⟨k,_,j,qj,kj⟩ := right
  obtain ⟨z,cz,sz,pz⟩ := restore_fixed_pin_history hg sg (strong_pull hf sf (.cons ⟨σ,s⟩ b))
    (strong_pull hg sg dp) (stepAt_pull hg sg st) r (fun _ h _ k => (fixed _ h _ k).1) ⟨w,sy,cx⟩
    ⟨⟨(k,j),kj⟩,subset_saturatedBy Q φ qj,d.1.subset qj⟩
    ⟨⟨(a,l),al⟩,ca,subset_saturatedBy P φ pl,pl⟩
  exact ⟨f z,cz,g z,restore _ sz pz,z.property⟩

end ZhukCSP.Simplified

