import ZhukCSP.ScopedNonlinearReduction
import ZhukCSP.InteriorBoxWitnesses
import ZhukCSP.NonlinearCaseDescent
import ZhukCSP.RankedKeySubnetworks

namespace ZhukCSP.StrategyStage

variable {V J L A : Type} [Fintype V] [Nonempty V] [Fintype A] [Fintype L] [Fintype J]
    {N : J → Table V A} {U : L → Table V A} {O I : Set V} [Fintype O] [Fintype I]
    {P T : StrategyStage V A m}

omit [Fintype A] [Fintype V] [Nonempty V] [Fintype J] [Fintype L] in
theorem sum_reduction_left {D E : Domains V A} {B : ∀ v, Set (DomainAt D v) → Prop}
    (red : StrategyReduction (Sum.elim N U) D B E) : StrategyReduction N D B E :=
  ⟨red.subset,fun a h r => red.one a h (.inl r),red.inhabited,red.typed⟩

omit [Fintype A] [Fintype V] [Nonempty V] [Fintype J] [Fintype L] in
theorem sum_reduction_right {D E : Domains V A} {B : ∀ v, Set (DomainAt D v) → Prop}
    (red : StrategyReduction (Sum.elim N U) D B E) : StrategyReduction U D B E :=
  ⟨red.subset,fun a h r => red.one a h (.inr r),red.inhabited,red.typed⟩

/-- For the interior the binary case uses its subdirect solution set. In the
other nonlinear cases we call ranked safety on the interior scope if its
rank fits. Outside that bound only pairwise solution witnesses are needed. -/
theorem interior_ranked_hit (used : ∀ r i, (U r).scope i ∈ I) {bound}
    (safe : SafeRestrictionBelow A m bound) {w} (uniform : T.InducedBy w)
    (cl : ∀ r, (U r).CompatibleOn T.domains T.op) (sd : SolutionsSubdirect U T.domains)
    (sat : ∃ s, NetworkSolution U T.domains s) {K : StrategyKind (m+2)} (nl : K ≠ .linear)
    (elig : K = .pc → PCStage T.op) {E} (red : StrategyReduction U T.domains (fun v => K.Block (T.op v)) E)
    (pairs : bound ≤ shapeRank (domainShapes (variableDomains (Subtype.val : I → V) T.domains)) →
      K = .central ∨ K = .pc → PairHits U T.domains E) : ∃ s, NetworkSolution U E s := by
  classical
  apply subdirect_nonlinear_hit cl sd nl red.typed
  intro kind
  by_cases small : shapeRank (domainShapes (variableDomains (Subtype.val : I → V) T.domains)) < bound
  · have onto := (scopeCover used T.domains).solutions_subdirect sd
    obtain ⟨s,hs⟩ := scope_safe_restrict used uniform cl (subdirect_cycle_consistent onto)
      (subdirect_irreducible onto) nl elig red sat (safe _ small)
    exact solution_pairHits red.subset hs
  · exact pairs (Nat.le_of_not_lt small) kind

/-- One nonlinear extension, with two separately scoped calls of 9.7.
The exterior can have a different satisfying assignment from the interior. -/
theorem joint_nonlinear_scoped (outside : ∀ r i, (N r).scope i ∈ O) (inside : ∀ r i, (U r).scope i ∈ I)
    (path : Prefix (OneOn (Sum.elim N U)) P T) (orig : CycleConsistent (Sum.elim N U) P.domains)
    (cc : CycleConsistent (scopeNetwork outside) (variableDomains Subtype.val T.domains))
    (irr : Irreducible (scopeNetwork outside) (variableDomains Subtype.val T.domains))
    (sat : ∃ s, NetworkSolution N T.domains s) (isd : T.SubdirectAt id (assignmentRows U))
    {w} (uniform : T.InducedBy w) {bound} (safe : SafeRestrictionBelow A m bound)
    (small : shapeRank (domainShapes (variableDomains (Subtype.val : O → V) T.domains)) < bound)
    (pick : T.NonlinearChoice)
    (pairs : bound ≤ shapeRank (domainShapes (variableDomains (Subtype.val : I → V) T.domains)) →
      ∀ {K : StrategyKind (m+2)} {E}, K = .central ∨ K = .pc → (K = .pc → PCStage T.op) →
        StrategyReduction (Sum.elim N U) T.domains (fun v => K.Block (T.op v)) E →
        (∀ v, Minimal (fun B => B.Nonempty ∧ K.Block (T.op v) B) (domainFiber T.domains E v)) →
        PairHits U T.domains E) :
    ∃ (E : Domains V A) (r : MinimalDomainStep T E), E ⊂ T.domains ∧ r.kind ≠ .linear ∧
      OneConsistent (Sum.elim N U) E ∧ (∃ s, NetworkSolution N E s) ∧ r.stage.SubdirectAt id (assignmentRows U) := by
  classical
  obtain ⟨K,nl,elig,v,B,ne,proper,typed⟩ := pick
  obtain ⟨E,red,pin,mins⟩ := zhuk_9_2 path orig nl elig ne typed
  let r := MinimalDomainStep.of_nonlinear nl elig red.subset mins
  have cl (j : L) := path.last.2.2 (.inr j)
  have sd : SolutionsSubdirect U T.domains := by
    intro i a ha; obtain ⟨s,hs,fit,e⟩ := isd.2 i ⟨a,ha⟩; exact ⟨s,⟨fit,hs⟩,e⟩
  obtain ⟨s,hs,fit⟩ := isd.1
  obtain ⟨y,hy⟩ := interior_ranked_hit inside safe uniform cl sd ⟨s,fit,hs⟩ nl elig (sum_reduction_right red)
    (fun high k => pairs high k elig red mins)
  have onto := r.solutions_subdirect cl sd hy
  refine ⟨E,r,strict_of_proper_pin red.subset proper pin,nl,red.one,
    scope_safe_restrict outside uniform (fun k => path.last.2.2 (.inl k)) cc irr nl elig
      (sum_reduction_left red) sat (safe _ small),⟨⟨y,hy.2,hy.1⟩,?_⟩⟩
  intro i b
  obtain ⟨z,hz,e⟩ := onto i b.val b.property
  exact ⟨z,hz.2,hz.1,e⟩

end ZhukCSP.StrategyStage
