import ZhukCSP.RectangularDividingPins

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y] {R : X → Y → Prop}
    {B C : Subalg X} {P : Subalg Y}

/-- Lemma 96. Traverse the right history. At a local edge the two pins must
meet inside the row algebra. A dividing edge is precisely the two-pin case. -/
theorem rectangular_pin_parent (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    (b : Strong B (Subalg.full X)) {s σ} (pin : StepAt (.factor s) σ C B) (p : Strong P (Subalg.full Y))
    (hit : ∃ x ∈ B.elts, ∃ y ∈ P.elts, R x y) (hull : ∃ x ∈ C.elts, ∃ y ∈ P.elts, RectHull R x y) :
    ∃ x ∈ C.elts, ∃ y ∈ P.elts, R x y := by
  have go {Q} (hist : TaggedHistory (Subalg.full Y) Q)
      (right : ∃ x ∈ B.elts, ∃ y ∈ Q.elts, R x y)
      (rel : ∃ x ∈ C.elts, ∃ y ∈ Q.elts, RectHull R x y) : ∃ x ∈ C.elts, ∃ y ∈ Q.elts, R x y := by
    induction hist with
    | root =>
      obtain ⟨a,ca⟩ := C.live; obtain ⟨z,az⟩ := sd.1 a; exact ⟨a,ca,z,trivial,az⟩
    | @next E Q T τ old edge ih =>
      obtain ⟨x,bx,y,qy,xy⟩ := right; obtain ⟨a,ca,z,qz,az⟩ := rel
      obtain ⟨c,cc,d,ed,cd⟩ := ih ⟨x,bx,y,edge.1.subset qy,xy⟩ ⟨a,ca,z,edge.1.subset qz,az⟩
      cases T with
      | factor t => exact rectangular_dividing_pins cl sd b old.strong pin edge ⟨c,cc,d,ed,cd⟩ ⟨x,bx,y,qy,xy⟩ ⟨a,ca,z,qz,az⟩
      | localStep t =>
        let W := relationCarrier cl
        let f (w : W) := w.val.1; let g (w : W) := w.val.2
        have hf : W.Hom X f := fun _ _ => rfl; have hg : W.Hom Y g := fun _ _ => rfl
        have sf (a : X) : ∃ w, f w = a := by obtain ⟨j,e⟩ := sd.1 a; exact ⟨⟨(a,j),e⟩,rfl⟩
        have sg (j : Y) : ∃ w, g w = j := by obtain ⟨a,e⟩ := sd.2 j; exact ⟨⟨(a,j),e⟩,rfl⟩
        let _ : Nonempty W := ⟨⟨(x,y),xy⟩⟩
        obtain ⟨w,_,cw,qw⟩ := local_factor_inside (V := Subalg.full W) (.refl _) (strong_pull hf sf b)
          (strong_pull hg sg old.strong) (stepAt_pull hf sf pin) (stepAt_pull hg sg edge)
          ⟨⟨(c,d),cd⟩,trivial,cc,ed⟩ ⟨⟨(x,y),xy⟩,trivial,bx,qy⟩
        exact ⟨f w,cw,g w,qw,w.property⟩
  exact go p.tagged.some hit hull

/-- A finite intersection of dividing pins can be realized by a history
using only pins of its stated type (Lemma 23 on a rooted parent). -/
inductive FactorPath {X : StrategyCarrier m} (t : DividingType) : Subalg X → Subalg X → Prop
  | refl (B : Subalg X) : FactorPath t B B
  | cons {C E B : Subalg X} : Step (.factor t) C E → FactorPath t E B → FactorPath t C B

omit [Nonempty X] in
theorem FactorPath.strong {t} {P Q : Subalg X} (h : FactorPath t P Q) : Strong P Q := by
  induction h with
  | refl => exact .refl _
  | cons e _ ih => exact .cons e ih

theorem multi_factor_path {t} (b : Strong B (Subalg.full X)) (multi : MultiStep t C B) : FactorPath t C B := by
  classical
  obtain ⟨n,U,st,mem⟩ := multi
  obtain ⟨a,ca⟩ := C.live
  let P (s : Finset (Fin n)) : Subalg X := {
    elts := {x ∈ B.elts | ∀ j ∈ s, x ∈ (U j).elts}
    live := ⟨a,((mem a).mp ca).1,fun i _ => ((mem a).mp ca).2 i⟩
    closed := fun k x h => ⟨B.closed k _ (fun j => (h j).1),fun i hi => (U i).closed k _ (fun j => (h j).2 i hi)⟩ }
  have go (s : Finset (Fin n)) : FactorPath t (P s) B := by
    induction s using Finset.induction_on with
    | empty =>
      have eqn : P ∅ = B := Subalg.ext (by ext x; simp [P])
      exact eqn.symm ▸ FactorPath.refl B
    | insert i s _ ih =>
      obtain ⟨σ,e⟩ := st i
      have live : ((P s).elts ∩ (U i).elts).Nonempty := ⟨a,
        ⟨((mem a).mp ca).1,fun j _ => ((mem a).mp ca).2 j⟩,((mem a).mp ca).2 i⟩
      have child : (P s).meet (U i) live = P (insert i s) := by
        apply Subalg.ext; ext x
        change ((_ ∧ _) ∧ _) ↔ _ ∧ ∀ j ∈ insert i s, _
        rw [Finset.forall_mem_insert]; tauto
      have parent (h) : (P s).meet B h = P s := Subalg.ext (Set.inter_eq_left.mpr (fun _ hx => hx.1))
      have typed := strong_meet_step (ih.strong.trans b) b e live
      simp only [child,parent] at typed
      exact typed.elim (fun h => h.symm ▸ ih) (fun h => .cons ⟨_,h⟩ ih)
  have eqn : P Finset.univ = C := by
    apply Subalg.ext; ext x; rw [mem]; change (_ ∧ ∀ j ∈ Finset.univ, _) ↔ _; simp
  exact eqn ▸ go Finset.univ

end ZhukCSP.Simplified

