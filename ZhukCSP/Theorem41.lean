import ZhukCSP.Theorem41FromFreeParent
import ZhukCSP.FreeParentCoverStep

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Finite J] [Fintype A] {S : StrategyStage V A m}
    {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- Both assertions of Theorem 41. Every crucial network has the all-cut parallelogram property and the structural alternative. A one-consistent binary absorbing or central reduction of a strong box preserves solutions. -/
theorem zhuk_41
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
      ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (U v).elts) :=
  theorem41_from_free_parent (free_parent_cover_step S) distinct essential cl cc irr B root one

end ZhukCSP.Simplified
