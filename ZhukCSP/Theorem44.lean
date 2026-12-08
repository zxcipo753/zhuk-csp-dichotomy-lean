import ZhukCSP.Theorem44FromFreeParent
import ZhukCSP.FreeParentCoverStep

namespace ZhukCSP.Simplified

variable {V J A G : Type} [Fintype V] [Finite J] [Fintype A] [AddCommGroup G]
    {S : StrategyStage V A m} {net : J → Table V A}

/-- The parameter set of a linked linear instance with distinct essential columns is empty, full, or a fibre of a surjective homomorphism to a prime field. -/
theorem zhuk_44 (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    {φ : G → ((v : V) → (P v).group)}
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    (distinct : ∀ r, Function.Injective (net r).scope) (ess : ∀ r i, (net r).essentialColumn S.domains i)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (linked : InstanceLinked net S.domains) (free : ∀ v, SFree (domainAlg S.special v))
    (all : SolutionsSubdirect (fun r => (net r).cover S.op) S.domains)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover S.op).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net S.domains, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g = c} := by
  let _ (v : V) : Nonempty (DomainAt S.domains v) := ⟨(P v).origin⟩
  exact theorem44_from_free_parent P (free_parent_cover_step S) hom distinct ess cl cc irr linked free all weak

end ZhukCSP.Simplified
