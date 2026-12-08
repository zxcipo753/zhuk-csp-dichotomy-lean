import ZhukCSP.TaggedStrongHistories

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {A B E U : Subalg X}

/-- The two conclusions of Lemma 77. In the first branch saturation stays in the
selected class and the meet of the preceding tags with θ is contained in σ. -/
def SaturationAlternative (h : TaggedHistory A E) (σ θ : Congruence (algebra X)) (B : Subalg X) :=
  ((∀ x y, θ.r x y → h.kernel.r x y → σ.r x y) ∧
    ∀ x ∈ saturation B θ ∩ E.elts, ∀ y ∈ saturation B θ ∩ E.elts, σ.r x y) ∨
  ∀ y ∈ E.elts, ∃ x ∈ saturation B θ ∩ E.elts, σ.r x y

/-- From a common class at the dividing parent, the selected fibre retains all
labels after any suffix. The congruence θ is arbitrary on the original algebra. -/
theorem saturation_from_parent (h : TaggedHistory A E) (law : ParentLift h)
    {t σ} (edge : StepAt (.factor t) σ U E) (later : Strong B U) (θ : Congruence (algebra X)) :
    SaturationAlternative h σ θ B := by
  classical
  obtain ⟨sub,F,ker,_,star,free,q,cls⟩ := edge
  have atq (x) (hx : x ∈ U.elts) := ((Set.ext_iff.mp cls x).mp hx).2
  let K := infCongruence θ h.kernel
  by_cases inc : ∀ x y, K.r x y → σ.r x y
  · left; refine ⟨fun x y xy k => inc x y ⟨xy,k⟩,?_⟩
    have pinned (x) (rx : x ∈ saturation B θ ∩ E.elts) : F.map x = q := by
      obtain ⟨⟨b,hb,rel⟩,ex⟩ := rx
      have ub := later.subset hb
      exact ((ker _ _).mp (inc x b ⟨rel,h.fixed x b ex (sub.subset ub)⟩)).trans (atq b ub)
    exact fun x hx y hy => (ker _ _).mpr ((pinned x hx).trans (pinned y hy).symm)
  push Not at inc
  obtain ⟨a,b,xy,off⟩ := inc
  obtain ⟨w,hw,same⟩ := law F K star free (fun _ _ rel => rel.2)
    ⟨a,b,xy,fun eqn => off ((ker _ _).mpr eqn)⟩
  let Q := (E.image F.hom).alg
  let _ : Nonempty Q := (E.image F.hom).live.to_subtype
  let R (i : Q) (x : X) := ∃ y ∈ E.elts, F.map y = i.val ∧ θ.r y x
  have comp : Compatible (algebra Q) (algebra X) R := by
    intro s i x h; choose y ey fy ry using h
    exact ⟨X.op y,E.closed s y ey,(F.hom s _).trans (congrArg F.target.op (funext fy)),θ.compat s _ _ ry⟩
  obtain ⟨c,hc⟩ := U.live
  let d : Q := ⟨q,c,sub.subset hc,atq c hc⟩
  have seed (i : Q) : ∃ x ∈ U.elts, R i x :=
    ⟨w d,(Set.ext_iff.mp cls _).mpr ⟨(hw d).1,(hw d).2⟩,w i,(hw i).1,(hw i).2,(same i d).1⟩
  have anchor (x) (hx : x ∈ U.elts) : R d x := ⟨x,sub.subset hx,atq x hx,θ.refl x⟩
  right; intro y ey
  obtain ⟨x,bx,z,ez,fz,rel⟩ := anchored_projection free comp later ⟨d,anchor⟩ seed ⟨F.map y,y,ey,rfl⟩
  exact ⟨z,⟨⟨x,bx,rel⟩,ez⟩,(ker _ _).mpr fz⟩

def TaggedHistory.prepared {A : Subalg X} : {B : Subalg X} → TaggedHistory A B → Prop
  | _, .root => True
  | _, .next p _ => p.prepared ∧ ParentLift p

/-- Walk down the prefix while the target quotient continues to be computed on B. -/
theorem prefix_class_lift [Nonempty X] (h : TaggedHistory (Subalg.full X) E) (ready : h.prepared)
    (later : Strong B E) (F : Factor X) (K : Congruence (algebra X))
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (below : ∀ x y, K.r x y → h.kernel.r x y)
    (off : ∃ x y, K.r x y ∧ F.map x ≠ F.map y) : ClassLift (F.label B) K E.elts := by
  let _ : Nonempty (B.image F.hom).alg := (B.image F.hom).live.to_subtype
  have supported (b) (hb : b ∈ B.elts) : b ∈ support (F.label B) := ⟨⟨_,b,hb,rfl⟩,rfl⟩
  induction h with
  | root => exact ambient_class_lift F B K star free off
  | @next P C T σ p st ih =>
    have tail : Strong B P := later.trans (.cons ⟨σ,st⟩ (.refl _))
    have prev := ih ready.1 tail (fun x y k => (below x y k).1)
    obtain ⟨b,hb⟩ := B.live
    have hit : (support (F.label B) ∩ C.elts).Nonempty := ⟨b,supported b hb,later.subset hb⟩
    cases T with
    | localStep t =>
      apply prev.local_step free (F.label_compatible B) st hit
      intro G both live
      obtain ⟨b,bb,bg⟩ := strong_meets_both tail both live
      exact ⟨b,supported b bb,tail.subset bb,bg⟩
    | factor t =>
      apply prev.factor_pin free (F.label_compatible B) st (fun x y k => (below x y k).2) _ hit
      rw [F.support_label B]
      exact (saturation_from_parent p ready.2 st later F.kernel).imp And.right id

theorem TaggedHistory.prepare [Nonempty X] (h : TaggedHistory (Subalg.full X) B) : h.prepared := by
  induction h with
  | root => trivial
  | next p _ ih => exact ⟨ih,fun F K star free le off => prefix_class_lift p ih (.refl _) F K star free le off⟩

theorem TaggedHistory.parent_lift [Nonempty X] (h : TaggedHistory (Subalg.full X) B) : ParentLift h :=
  fun F K star free le off => prefix_class_lift h h.prepare (.refl _) F K star free le off

/-- Lemma 77 for arbitrary mixed histories. -/
theorem dividing_saturation [Nonempty X] (h : TaggedHistory (Subalg.full X) E) {t σ}
    (edge : StepAt (.factor t) σ U E) (later : Strong B U) (θ : Congruence (algebra X)) :
    SaturationAlternative h σ θ B := saturation_from_parent h h.parent_lift edge later θ

end ZhukCSP.Simplified

