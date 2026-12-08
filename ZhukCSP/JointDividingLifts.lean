import ZhukCSP.RelativeStrongTraces

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {A B C E U : Subalg X}

def Factor.parentLabel (F : Factor X) (B : Subalg X) (q : (B.image F.hom).alg) (x : X) :=
  x ∈ B.elts ∧ F.label B q x

theorem Factor.parentLabel_compatible (F : Factor X) (B : Subalg X) :
    Compatible (algebra (B.image F.hom).alg) (algebra X) (F.parentLabel B) :=
  fun s q x h => ⟨B.closed s x (fun j => (h j).1),F.label_compatible B s q x (fun j => (h j).2)⟩

theorem Factor.parentLabel_support (F : Factor X) (B : Subalg X) : support (F.parentLabel B) = B.elts :=
  Set.ext fun x => ⟨fun ⟨_,hx,_⟩ => hx,fun h => ⟨⟨F.map x,x,h,rfl⟩,h,rfl⟩⟩

def JointLift (left : TaggedHistory A B) (right : TaggedHistory A C) :=
  ∀ (F : Factor X) (K : Congruence (algebra X)),
    (∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y)) →
    BACFree (B.image F.hom).alg → (∀ x y, K.r x y → left.kernel.r x y ∧ right.kernel.r x y) →
    (∃ x y, K.r x y ∧ F.map x ≠ F.map y) → ClassLift (F.parentLabel B) K C.elts

/-- In the singleton branch the inclusion is global and remembers both lists
of dividing congruences. -/
def JointAlternative (l : TaggedHistory A B) (r : TaggedHistory A C) (σ : Congruence (algebra X)) :=
  ((∀ x y, l.kernel.r x y → r.kernel.r x y → σ.r x y) ∧
    ∀ x ∈ C.elts ∩ B.elts, ∀ y ∈ C.elts ∩ B.elts, σ.r x y) ∨
  ∀ y ∈ B.elts, ∃ x ∈ C.elts ∩ B.elts, σ.r x y

theorem joint_alternative_of_lift (l : TaggedHistory A B) (r : TaggedHistory A C)
    (lift : JointLift l r) {t σ} (edge : StepAt (.factor t) σ U B) : JointAlternative l r σ := by
  classical
  let K := infCongruence l.kernel r.kernel
  by_cases inc : ∀ x y, K.r x y → σ.r x y
  · exact Or.inl ⟨fun x y e f => inc x y ⟨e,f⟩,fun x hx y hy =>
      inc x y ⟨l.fixed _ _ hx.2 hy.2,r.fixed _ _ hx.1 hy.1⟩⟩
  push Not at inc
  obtain ⟨a,b,xy,off⟩ := inc
  obtain ⟨_,F,ker,_,star,free,_⟩ := edge
  obtain ⟨w,hw,_⟩ := lift F K star free (fun _ _ k => k) ⟨a,b,xy,fun e => off ((ker _ _).mpr e)⟩
  right; intro y hy
  let d : (B.image F.hom).alg := ⟨F.map y,y,hy,rfl⟩
  exact ⟨w d,⟨(hw d).1,(hw d).2.1⟩,(ker _ _).mpr (hw d).2.2⟩

/-- Advance the second history using the two assertions only at its predecessor,
in both orientations. -/
theorem joint_lift_next {l : TaggedHistory A B} {r : TaggedHistory A E} {T σ}
    (edge : StepAt T σ C E) (prev : JointLift l r) (rev : JointLift r l)
    (meet : MeetsBoth B.elts E) (live : (B.elts ∩ C.elts).Nonempty) : JointLift l (.next r edge) := by
  intro F K star free le off
  let _ : Nonempty (B.image F.hom).alg := (B.image F.hom).live.to_subtype
  have h := prev F K star free (fun x y k => ⟨(le x y k).1,(le x y k).2.1⟩) off
  have hit := (F.parentLabel_support B).symm ▸ live
  cases T with
  | localStep t =>
    exact h.local_step free (F.parentLabel_compatible B) edge hit
      ((F.parentLabel_support B).symm ▸ meet)
  | factor t =>
    have alt : ClassAlternative σ B.elts E := (joint_alternative_of_lift r l rev edge).imp And.right id
    exact h.factor_pin free (F.parentLabel_compatible B) edge (fun x y k => (le x y k).2.2)
      ((F.parentLabel_support B).symm ▸ alt) hit

theorem joint_meeting_next {l : TaggedHistory A B} {r : TaggedHistory A E} {T σ}
    (edge : StepAt T σ C E) (rev : JointLift r l) (old : MeetsBoth E.elts B)
    (swapped : MeetsBoth B.elts E) (live : (B.elts ∩ C.elts).Nonempty) : MeetsBoth C.elts B := by
  let P := B.meet E (live.mono (Set.inter_subset_inter_right _ edge.1.subset))
  let U := B.meet C live
  have traced : U = P ∨ StepAt T σ U P := by
    cases T with
    | localStep t => exact local_step_on_meet edge live swapped
    | factor t => exact factor_step_on_meet edge live ((joint_alternative_of_lift r l rev edge).imp And.right id)
  intro G both occ
  obtain ⟨a,ea,ba,ga⟩ := old G both occ
  have start : ∃ x ∈ P.elts, x ∈ G := ⟨a,⟨ba,ea⟩,ga⟩
  have finish : ∃ x ∈ U.elts, x ∈ G := by
    rcases traced with eqn | st
    · exact eqn.symm ▸ start
    · exact step_meets_both ⟨σ,st⟩ (both.restrict (fun _ hx => hx.1)) start
  obtain ⟨x,⟨bx,cx⟩,gx⟩ := finish
  exact ⟨x,cx,bx,gx⟩

end ZhukCSP.Simplified

