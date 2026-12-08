import ZhukCSP.JointStrategyHistory

namespace ZhukCSP.StrategyStage

variable {V J L A : Type} [Fintype V] [Fintype J] [Fintype L] [Fintype A]
    {N : J → Table V A} {U : L → Table V A} {O I : Set V} [Fintype O] [Fintype I]
    {P S : StrategyStage V A m}

/-- At interior ranks outside the available induction hypothesis, the only
pairs requested belong to the selected minimal central or PC reduction. -/
def InteriorPairCondition (N : J → Table V A) (U : L → Table V A) (O I : Set V)
    [Fintype O] [Fintype I] (P S : StrategyStage V A m) (bound : Nat) : Prop :=
  ∀ (T : StrategyStage V A m), JointHistory N U O P S T →
    bound ≤ shapeRank (domainShapes (variableDomains (Subtype.val : I → V) T.domains)) →
    ∀ {K : StrategyKind (m+2)} {E}, K = .central ∨ K = .pc → (K = .pc → PCStage T.op) →
      StrategyReduction (Sum.elim N U) T.domains (fun v => K.Block (T.op v)) E →
      (∀ v, Minimal (fun B => B.Nonempty ∧ K.Block (T.op v) B) (domainFiber T.domains E v)) →
      PairHits U T.domains E

/-- Extend and iterate the actual projected and minimal histories until shared
variables are singletons. The recursive measure counts remaining variable-value
pairs. The rank bound for an application of safety is established separately. -/
theorem joint_corner_descent (outside : ∀ r i, (N r).scope i ∈ O) (inside : ∀ r i, (U r).scope i ∈ I)
    (initial : Prefix (OneOn (Sum.elim N U)) P S)
    (orig : CycleConsistent (Sum.elim N U) P.domains) {w} (uniform : P.InducedBy w)
    (cc : CycleConsistent (scopeNetwork outside) (variableDomains Subtype.val S.domains))
    (irr : Irreducible (scopeNetwork outside) (variableDomains Subtype.val S.domains))
    {cut : Set O} (corners : ∀ s, NetworkSolution N S.domains s →
      (fun i : O => s i.val) ∈ cornerExtension cut (S.boundaryAt (assignmentRows U) id O))
    {bound} (safe : SafeRestrictionBelow A m bound)
    (small : shapeRank (domainShapes (variableDomains (Subtype.val : O → V) S.domains)) < bound)
    (pairs : InteriorPairCondition N U O I P S bound)
    {T : StrategyStage V A m} (h : JointHistory N U O P S T) : ∃ z, NetworkSolution (Sum.elim N U) T.domains z := by
  classical
  by_cases single : ∀ v ∈ O, v ∈ I → Subsingleton (DomainAt T.domains v)
  · exact h.glue outside inside single
  push Not at single
  obtain ⟨u,ou,_,nu⟩ := single
  let _ : Nonempty V := ⟨u⟩
  let _ : Nontrivial (DomainAt T.domains u) := nu
  have iw := h.joint.inside.inducedBy uniform
  obtain ⟨s,sol⟩ := h.sat
  have advance : ∃ F : StrategyStage V A m, F.domains ⊂ T.domains ∧ JointHistory N U O P S F := by
    by_cases pick : T.NonlinearChoice
    · have base := initial.inside.inducedBy uniform
      have initialCl (r : J) := initial.last.2.2 (.inl r)
      have cur := h.exterior.inherits (scope_compatible outside initialCl) cc irr
        ((scopeCover outside T.domains).solution sol)
      obtain ⟨E,r,drop,nl,one,sat,sd⟩ := joint_nonlinear_scoped outside inside h.joint orig cur.1 cur.2
        ⟨s,sol⟩ h.projected.toPrefix.last.1 iw safe ((h.exterior_rank base).trans_lt small) pick (pairs T h)
      let e : Edge T r.stage := ⟨r.stage_inside,r.kind,fun v => (r.minimal v).1.2⟩
      exact ⟨r.stage,drop,h.snoc e (fun l => (nl l).elim) (r.onVars _) one sd sat⟩
    · let a := fromTuple s sol.1
      have bf := (exclusions_of_no_choice pick).1
      have old := h.projected.toPrefix.inside
      have corner := corners s ⟨fun v => old.subset (sol.1 v),sol.2⟩
      obtain ⟨F,e,_,vis,proj,sd,one,t,ht,_⟩ := case_two_joint_step h.projected (fun _ k => k.1) (fun _ k => k.2)
        bf (fun j => h.joint.last.2.2 (.inl j)) (fun p hp j => h.joint.last.1 p hp (.inl j)) sol outside corner
      have proper := proper_class_of_no_choice pick (a u)
      have drop := strict_of_proper_pin e.subset proper (le_of_eq (vis ⟨u,ou⟩))
      exact ⟨F,drop,h.snoc e (fun _ => proj) (exterior_class_step e.toInside a bf vis) one sd ⟨t,ht⟩⟩
  obtain ⟨F,drop,child⟩ := advance
  obtain ⟨z,hz⟩ := joint_corner_descent outside inside initial orig uniform cc irr corners safe small pairs (T := F) child
  exact ⟨z,fun v => drop.subset (hz.1 v),hz.2⟩
termination_by T.domains.card
decreasing_by exact Finset.card_lt_card drop

end ZhukCSP.StrategyStage
