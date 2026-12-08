import ZhukCSP.MixedStrongIntersection

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {D C B : Subalg X}

/-- Lemma 20(t). Both the dividing congruence and the local type survive
a proper occupied intersection. -/
theorem strong_meet_step (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    {T σ} (edge : StepAt T σ C B) (live : (D.elts ∩ C.elts).Nonempty) :
    let parent := D.meet B (live.mono (Set.inter_subset_inter_right _ edge.1.subset))
    let child := D.meet C live
    child = parent ∨ StepAt T σ child parent := by
  obtain ⟨x,dx,cx⟩ := live
  have old : (B.elts ∩ D.elts).Nonempty := ⟨x,edge.1.subset cx,dx⟩
  cases T with
  | localStep t => exact local_step_on_meet edge ⟨x,dx,cx⟩ (simultaneous_mixed_intersection b d old)
  | factor t =>
    have alt := dividing_mixed_intersection b.tagged.some d.tagged.some old edge
    exact factor_step_on_meet edge ⟨x,dx,cx⟩ (alt.imp And.right id)

/-- Restrict a segment of a mixed history inside an independent rooted parent. -/
theorem strong_meet_segment (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    (path : Strong C B) (live : (D.elts ∩ C.elts).Nonempty) :
    Strong (D.meet C live) (D.meet B (live.mono (Set.inter_subset_inter_right _ path.subset))) := by
  induction path with
  | refl => exact .refl _
  | @cons C E B T edge earlier ih =>
    obtain ⟨σ,st⟩ := edge
    have old := live.mono (Set.inter_subset_inter_right _ st.1.subset)
    have rest := ih b old
    rcases strong_meet_step d (earlier.trans b) st live with eqn | step
    · exact eqn.symm ▸ rest
    · exact .cons ⟨σ,step⟩ rest

theorem strong_meet_left (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    (live : (D.elts ∩ B.elts).Nonempty) : Strong (D.meet B live) D := by
  have path := strong_meet_segment d (.refl _) b live
  have eqn : D.meet (Subalg.full X) (D.live.mono (fun _ hx => ⟨hx,trivial⟩)) = D := Subalg.ext (Set.inter_univ _)
  rw [eqn] at path; exact path

/-- Lemma 20(i). -/
theorem strong_meet_root (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    (live : (D.elts ∩ B.elts).Nonempty) : Strong (D.meet B live) (Subalg.full X) :=
  (strong_meet_left d b live).trans d

/-- Comparable rooted parents are joined by a strong history. -/
theorem strong_of_included (d : Strong D (Subalg.full X)) (b : Strong B (Subalg.full X))
    (le : D.elts ⊆ B.elts) : Strong D B := by
  have live : (B.elts ∩ D.elts).Nonempty := D.live.mono (fun _ hx => ⟨le hx,hx⟩)
  have eqn : B.meet D live = D := Subalg.ext (Set.inter_eq_right.mpr le)
  exact eqn ▸ strong_meet_left b d live

end ZhukCSP.Simplified

