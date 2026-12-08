import ZhukCSP.JointDividingLifts

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

/-- Both assertions of Lemma 78, by induction on the sum of the lengths of the
two independent histories. The class-lift assertion keeps the representatives
in one prescribed congruence class up to choice of the class. -/
theorem mixed_strong_intersection (l : TaggedHistory (Subalg.full X) B)
    (r : TaggedHistory (Subalg.full X) C) (live : (B.elts ∩ C.elts).Nonempty) :
    JointLift l r ∧ MeetsBoth C.elts B := by
  suffices byLength : ∀ n, ∀ {B C : Subalg X} (l : TaggedHistory (Subalg.full X) B)
      (r : TaggedHistory (Subalg.full X) C), l.length + r.length = n →
      (B.elts ∩ C.elts).Nonempty → JointLift l r ∧ MeetsBoth C.elts B by
    exact byLength _ l r rfl live
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B C l r size hit
    cases r with
    | root =>
      constructor
      · intro F K star free le off
        obtain ⟨w,hw,same⟩ := l.parent_lift F K star free (fun x y k => (le x y k).1) off
        exact ⟨w,fun i => ⟨trivial,hw i⟩,same⟩
      · exact fun _ _ ⟨x,bx,gx⟩ => ⟨x,trivial,bx,gx⟩
    | @next E C T σ p e =>
      change l.length + (p.length + 1) = n at size
      have prev := hit.mono (Set.inter_subset_inter_right _ e.1.subset)
      have direct := ih _ (show l.length + p.length < n by omega) l p rfl prev
      have rev := ih _ (show p.length + l.length < n by omega) p l rfl
        (show (E.elts ∩ B.elts).Nonempty from Set.inter_comm B.elts E.elts ▸ prev)
      exact ⟨joint_lift_next e direct.1 rev.1 rev.2 hit,joint_meeting_next e rev.1 direct.2 rev.2 hit⟩

/-- Lemma 78(d), including global containment for the actual tags of both histories. -/
theorem dividing_mixed_intersection (l : TaggedHistory (Subalg.full X) B)
    (r : TaggedHistory (Subalg.full X) C) (live : (B.elts ∩ C.elts).Nonempty)
    {t σ} (edge : StepAt (.factor t) σ D B) : JointAlternative l r σ :=
  joint_alternative_of_lift l r (mixed_strong_intersection l r live).1 edge

theorem singleton_trace_kernel (l : TaggedHistory (Subalg.full X) B)
    (r : TaggedHistory (Subalg.full X) C) (live : (B.elts ∩ C.elts).Nonempty)
    {t σ} (edge : StepAt (.factor t) σ D B)
    (one : ∀ x ∈ C.elts ∩ B.elts, ∀ y ∈ C.elts ∩ B.elts, σ.r x y) :
    ∀ x y, l.kernel.r x y → r.kernel.r x y → σ.r x y := by
  rcases dividing_mixed_intersection l r live edge with h | all
  · exact h.1
  obtain ⟨a,ha⟩ := D.live
  obtain ⟨_,b,hb,miss⟩ := Set.ssubset_iff_exists.mp edge.1
  obtain ⟨u,hu,ua⟩ := all a (edge.1.subset ha)
  obtain ⟨v,hv,vb⟩ := all b hb
  obtain ⟨_,F,ker,_,_,_,_,cls⟩ := edge
  have ba := σ.trans (σ.symm vb) (σ.trans (one v hv u hu) ua)
  exact (miss ((Set.ext_iff.mp cls _).mpr ⟨hb,((ker _ _).mp ba).trans ((Set.ext_iff.mp cls a).mp ha).2⟩)).elim

/-- Lemma 78(s) on arbitrary independent strong parents. -/
theorem simultaneous_mixed_intersection (l : Strong B (Subalg.full X)) (r : Strong C (Subalg.full X))
    (live : (B.elts ∩ C.elts).Nonempty) : MeetsBoth C.elts B :=
  (mixed_strong_intersection l.tagged.some r.tagged.some live).2

end ZhukCSP.Simplified

