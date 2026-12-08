import ZhukCSP.CoherentListWeakenings
import ZhukCSP.EssentialParameterFibres

namespace ZhukCSP.Simplified

variable {V J A G : Type} [Fintype V] [Fintype A] [Fintype J] [AddCommGroup G]
    {S : StrategyStage V A m} {net : J → Table V A}

/-- Transfer the 5.7 parameter test on coherent raw tables to distinct
essential scopes. The scalar incidence proof covers every projected network. -/
theorem raw_parameter_fibres (P : ∀ v, LinearQuotientChart (domainAlg S.special v))
    {φ : G → ((v : V) → (P v).group)}
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    {w : V → Op A (m+2)} (law : ∀ v x, (S.op v x).val = w v (fun j => (x j).val))
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (free : ∀ v, SFree (domainAlg S.special v))
    (all : ∀ v a, (v,a) ∈ S.domains → ∃ x : DomainAssignment S.domains, (x v).val=a ∧
      ∀ r, (net r).hitsRaw S.domains w x)
    (weak : ∀ g r, ∃ x : DomainAssignment S.domains, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ (net r).hitsRaw S.domains w x) :
    let U := {g | ∃ x ∈ tableSolutions net S.domains, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g=c} := by
  classical
  let U := {g | ∃ x ∈ tableSolutions net S.domains, readClasses P x = φ g}
  by_cases empty : U = ∅
  · exact Or.inl empty
  obtain ⟨g,y,sy,_⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have live v : ∃ a, (v,a) ∈ S.domains := ⟨(y v).val,(y v).property⟩
  let K := (CompatibleCover.identity cl).uniqueScopes
  let E := K.map.comp (essential_network_cover K.child K.domains)
  let core (r : J) := (net r).coreTable S.domains
  have ce : CycleConsistent core S.domains ∧ Irreducible core S.domains :=
    E.inherits_of_solution cc irr ⟨fun v => (y v).property,sy⟩
  have sets : tableSolutions net S.domains = tableSolutions core S.domains :=
    Set.ext fun x => forall_congr' (fun r => ((net r).core_assignment S.domains x).symm)
  dsimp only
  rw [sets]
  apply essential_parameter_fibres (N := core) P hom (fun r => (K.child r).essential_scope_injective _ ((net r).unique_injective _))
    (fun r => (K.child r).essential_columns _ ((net r).unique_injective _))
    (fun r => (K.child r).essential_closed ((net r).unique_injective _) live (K.closed r))
    ce.1 ce.2 free
  · intro v a ha; obtain ⟨x,e,h⟩ := all v a ha
    exact ⟨x.values,⟨fun u => (x u).property,fun r => (net r).raw_to_core _ law live x (h r)⟩,e⟩
  · intro k r; obtain ⟨x,e,rest,h⟩ := weak k r
    exact ⟨x,e,fun s ne => ((net s).core_assignment _ x).mpr (rest s ne),(net r).raw_to_core _ law live x h⟩

end ZhukCSP.Simplified
