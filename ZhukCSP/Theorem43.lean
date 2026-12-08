import ZhukCSP.Theorem43From41
import ZhukCSP.FreeParentCoverStep

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A]
    {S : StrategyStage V A m} {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- Theorem 43. A single binary absorbing, central, or polynomially complete root restriction preserves satisfiability. Rows may contain repeated variables and inessential columns. -/
theorem zhuk_43
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (u : V) (C : Subalg (domainAlg S.special u)) {t : StrongType}
    (kind : t = .localStep .ba ∨ t = .localStep .central ∨ t = .factor .pc) (step : Step t C (Subalg.full _)) :
    (tableSolutions net S.domains).Nonempty ↔ ∃ x ∈ tableSolutions net S.domains, x u ∈ C.elts :=
  theorem43_from_free_parent (fun T => free_parent_cover_step T) cl cc irr u C kind step

end ZhukCSP.Simplified
