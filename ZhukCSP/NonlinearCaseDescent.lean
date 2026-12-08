import ZhukCSP.RankedSafeRestriction
import ZhukCSP.T3Gluing

namespace ZhukCSP.StrategyStage

variable {J L V A : Type} [Fintype J] [Fintype L] [Fintype V] [Fintype A]
    {N : J → Table V A} {U : L → Table V A} {S T : StrategyStage V A m}

/-- Case 1 of the extension in 9.9 on a joint strategy. The parent
instance on the first set of rows and the subnetwork on the second set
can have different solutions. The two uses of 9.7 are at the rank of T. -/
theorem case_one_joint_step (path : Prefix (OneOn (Sum.elim N U)) S T)
    (orig : CycleConsistent (Sum.elim N U) S.domains)
    (cc : CycleConsistent N T.domains) (irr : Irreducible N T.domains)
    (sat : ∃ s, NetworkSolution N T.domains s) (sd : SolutionsSubdirect U T.domains)
    {w} (uniform : T.InducedBy w) (safe : SafeRestrictionAt A m (shapeRank (domainShapes T.domains)))
    {K : StrategyKind (m+2)} (nl : K ≠ .linear) (elig : K = .pc → PCStage T.op)
    {u} {B : Set (DomainAt T.domains u)} (ne : B.Nonempty) (proper : B ≠ Set.univ)
    (block : K.Block (T.op u) B) :
    ∃ (E : Domains V A) (step : MinimalDomainStep T E), E ⊂ T.domains ∧ step.kind = K ∧
      StrategyReduction (Sum.elim N U) T.domains (fun v => K.Block (T.op v)) E ∧
      domainFiber T.domains E u ⊆ B ∧ (∃ s, NetworkSolution N E s) ∧
      SolutionsSubdirect U E ∧ (∃ s, NetworkSolution U E s) := by
  classical
  obtain ⟨E,red,pin,mins⟩ := zhuk_9_2 path orig nl elig ne block
  let step := MinimalDomainStep.of_nonlinear nl elig red.subset mins
  have left : StrategyReduction N T.domains (fun v => K.Block (T.op v)) E :=
    ⟨red.subset,fun p h r i e => red.one p h (.inl r) i e,red.inhabited,red.typed⟩
  have right : StrategyReduction U T.domains (fun v => K.Block (T.op v)) E :=
    ⟨red.subset,fun p h r i e => red.one p h (.inr r) i e,red.inhabited,red.typed⟩
  have clN (r : J) := path.last.2.2 (.inl r)
  have clU (r : L) := path.last.2.2 (.inr r)
  obtain ⟨a,_⟩ := ne
  obtain ⟨t,ht,_⟩ := sd u a.val a.property
  obtain ⟨t',ht'⟩ := safe U T rfl uniform clU (subdirect_cycle_consistent sd) (subdirect_irreducible sd)
    K nl elig right ⟨t,ht⟩
  exact ⟨E,step,strict_of_proper_pin red.subset proper pin,rfl,red,pin,
    safe N T rfl uniform clN cc irr K nl elig left sat,step.solutions_subdirect clU sd ht',t',ht'⟩

omit [Fintype J] [Fintype V] in
/-- At the terminal stage of 9.9 the copied solution supplies the exterior
rows and the original subnetwork supplies its interior. Singleton domains
are needed only on variables actually occurring on both sides of the cut. -/
theorem singleton_boundary_extension {net : J → Table V A} {E D : Domains V A} (le : E ⊆ D)
    (Ω : Set J) {s t : V → A} (inside : NetworkSolution (fun r : Ω => net r.val) E s)
    (outside : NetworkSolution (fun r : {r // r ∉ Ω} => net r.val) E t)
    (single : ∀ v, BoundaryVariable net Ω v → (rawDomain E v : Set A).Subsingleton) :
    ∃ z, NetworkSolution net D z := by
  obtain ⟨z,h⟩ := glue_constraint_cut Ω inside outside.1 (fun r hr => outside.2 ⟨r,hr⟩)
    (fun v hv => single v hv (mem_rawDomain.mpr (inside.1 v)) (mem_rawDomain.mpr (outside.1 v)))
  exact ⟨z,⟨fun v => le (h.1 v),h.2⟩⟩

end ZhukCSP.StrategyStage
