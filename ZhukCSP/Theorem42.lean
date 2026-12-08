import ZhukCSP.Theorem42From41
import ZhukCSP.FreeParentCoverStep

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- Every feasible cycle-consistent irreducible instance has a solution through the specified polynomially complete block at the root. -/
theorem zhuk_42
    [∀ v, Nonempty (DomainAt S.domains v)] (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) (irr : Irreducible net S.domains) (u : V)
    (C : Subalg (domainAlg S.special u)) (edge : Step (.factor .pc) C (Subalg.full _))
    (old : (tableSolutions net S.domains).Nonempty) : ∃ x ∈ tableSolutions net S.domains, x u ∈ C.elts :=
  theorem42_from_free_parent (fun T => free_parent_cover_step T) cl cc irr u C edge old

end ZhukCSP.Simplified
