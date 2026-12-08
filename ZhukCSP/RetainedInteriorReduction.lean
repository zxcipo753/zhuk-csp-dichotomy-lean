import ZhukCSP.RetainedDomainShapes

namespace ZhukCSP.StrategyStage

variable {V J L A : Type} [Fintype V] [Fintype L] [Fintype A]
    {N : J → Table V A} {U : L → Table V A} {O I : Set V} [Fintype O] [Fintype I]
    {P S : StrategyStage V A m}

/-- On high-rank histories it suffices to represent descendants of retained
shapes by onto homomorphisms from those shapes. The lifted 9.7 call uses
the ordinary starting rank. It returns both requested pins simultaneously. -/
theorem interior_pairs_of_retained {w} (uniform : P.InducedBy w)
    {bound} (safe : SafeRestrictionBelow A m bound) (small : shapeRank (domainShapes S.domains) < bound)
    (available : ∀ T, JointHistory N U O P S T →
      bound ≤ shapeRank (domainShapes (variableDomains (Subtype.val : I → V) T.domains)) → RepresentsRetained S T) :
    InteriorPairCondition N U O I P S bound := by
  intro T h high K E kind elig red _ i j
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨f,⟨F⟩,size⟩ := retained_presentation h.projected.toPrefix.inside.subset (available T h high)
  have onto : SolutionsSubdirect U T.domains := by
    intro v a ha
    obtain ⟨s,rows,fit,eqn⟩ := h.projected.toPrefix.last.1.2 v ⟨a,ha⟩
    exact ⟨s,⟨fit,rows⟩,eqn⟩
  have nl : K ≠ .linear := by rcases kind with rfl | rfl <;> intro eqn <;> cases eqn
  obtain ⟨s,hs⟩ := F.ranked_hit nl (fun pc => onVars_pcStage f (elig pc))
    (fun r => h.joint.last.2.2 (.inr r)) onto (sum_reduction_right red)
    (onVars_induced f (h.joint.inside.inducedBy uniform)) (safe _ (size.trans_lt small))
  exact solution_pairHits red.subset hs i j

end ZhukCSP.StrategyStage
