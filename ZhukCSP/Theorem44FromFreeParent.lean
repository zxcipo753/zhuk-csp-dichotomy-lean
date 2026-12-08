import ZhukCSP.StructuralCoverInduction
import ZhukCSP.Theorem44From41
import ZhukCSP.ParameterImageReduction

namespace ZhukCSP.Simplified

variable {V J A G : Type} [Fintype V] [Finite J] [Fintype A] [AddCommGroup G]
    {S : StrategyStage V A m} {net : J → Table V A}

/-- The complete parameter classification on tables with distinct essential
columns, reduced to the free-parent case of 41. The parameter group can have
arbitrary characteristic, including factors annihilated by the map. -/
theorem theorem44_from_free_parent (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    (build : @FreeParentCoverStep V A _ _ m S (fun v => ⟨(P v).origin⟩))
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
  let B := readClasses P '' tableSolutions net S.domains
  change φ ⁻¹' B = ∅ ∨ φ ⁻¹' B = Set.univ ∨ _
  apply classify_on_parameter_image B (class_sum_idem P) hom
  intro K ψ idem hψ lift
  apply theorem44_from_crucial_alternative P idem hψ distinct cl cc linked free all
  · intro k r; obtain ⟨g,eg⟩ := lift k; exact eg.symm ▸ weak g r
  · intro C root one crucial
    exact (structure_below_of_free_parent build _ net C (Nat.lt_succ_self _) distinct ess cl cc irr root one crucial).2

end ZhukCSP.Simplified
