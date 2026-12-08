import ZhukCSP.StructuralCoverInduction

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Finite J] [Fintype A] {S : StrategyStage V A m}
    {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- Both assertions of Theorem 41 at the same parent. The remaining
free-parent construction is required uniformly on smaller weakenings. -/
theorem theorem41_from_free_parent (build : FreeParentCoverStep S)
    (distinct : ∀ r, Function.Injective (net r).scope)
    (essential : ∀ r i, (net r).essentialColumn S.domains i)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (B : ∀ v, Subalg (domainAlg S.special v))
    (root : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts))) :
    (CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts} →
      (∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains) ∧
      CrucialCoverAlternative net S (fun v => (B v).elts)) ∧
    (∀ U : ∀ v, Subalg (domainAlg S.special v),
      (∀ v, U v = B v ∨ Step (.localStep .ba) (U v) (B v) ∨ Step (.localStep .central) (U v) (B v)) →
      OneConsistent net (boxDomains S.domains (fun v => (U v).elts)) →
      (∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts) →
      ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (U v).elts) := by
  have below := structure_below_of_free_parent build
  exact ⟨below _ net B (Nat.lt_succ_self _) distinct essential cl cc irr root one,
    fun U steps reduced old => ranked_local_safety distinct cl cc irr B U root steps reduced old (below _)⟩

end ZhukCSP.Simplified
