import ZhukCSP.CrucialStructureRank

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

theorem select_essential_crucial (distinct : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) {box : Set (DomainAssignment S.domains)}
    (ne : box.Nonempty) (bad : ¬ ∃ x ∈ box, x ∈ tableSolutions net S.domains) :
    ∃ (K : Type) (_ : Finite K) (N : K → Table V A) (G : ExpandedCover net S.domains N S.domains),
      G.parent = id ∧ (∀ r, Function.Injective (N r).scope) ∧ (∀ r i, (N r).essentialColumn S.domains i) ∧
      (∀ r, (N r).CompatibleOn S.domains S.op) ∧ CrucialRows N S.domains S.op box := by
  obtain ⟨F,c⟩ := select_scoped_crucial distinct cl ne bad
  let N (k : F.Index) := (F.table k).essentialTable S.domains
  let G := F.cover.comp (essential_network_cover F.table S.domains)
  have inj (k) : Function.Injective (F.table k).scope := distinct (F.origin k)
  obtain ⟨a,_⟩ := ne
  have live (v) : ∃ b, (v,b) ∈ S.domains := ⟨_,(a v).property⟩
  exact ⟨F.Index,F.finite,N,G,rfl,fun k => (F.table k).essential_scope_injective _ (inj k),
    fun k => (F.table k).essential_columns _ (inj k),fun k => (F.table k).essential_closed (inj k) live (F.compatible k),
    crucial_essential_rows inj live c⟩

variable [∀ v, Nonempty (DomainAt S.domains v)]

/-- The safety step of the mass induction for 41(2). A failed restriction
gives a normalized crucial weakening on the same variables at strictly
smaller mass. Both possible structural outcomes give contradictions. -/
theorem ranked_local_safety (distinct : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (B U : ∀ v, Subalg (domainAlg S.special v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (steps : ∀ v, U v = B v ∨ Step (.localStep .ba) (U v) (B v) ∨ Step (.localStep .central) (U v) (B v))
    (one : OneConsistent net (boxDomains S.domains (fun v => (U v).elts)))
    (old : ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts)
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (U v).elts := by
  classical
  by_contra absent
  choose a ha using fun v => (U v).live
  let box : Set (DomainAssignment S.domains) := {x | ∀ v, x v ∈ (U v).elts}
  obtain ⟨K,fin,N,G,same,inj,ess,closed,crucial⟩ :=
    select_essential_crucial distinct cl (box := box) ⟨a,ha⟩ (fun ⟨x,bx,sx⟩ => absent ⟨x,sx,bx⟩)
  let _ : Finite K := fin
  obtain ⟨x,sx,bx⟩ := old
  have ns : NetworkSolution net S.domains x.values := ⟨fun v => (x v).property,sx⟩
  obtain ⟨cyc,irred⟩ := G.inherits_of_solution cc irr ns
  have small (v) : (U v).elts ⊆ (B v).elts := by
    rcases steps v with e | ⟨_,s⟩ | ⟨_,s⟩
    · exact e ▸ Set.Subset.rfl
    · exact s.1.subset
    · exact s.1.subset
  have root (v) : Strong (U v) (Subalg.full (domainAlg S.special v)) := by
    rcases steps v with e | e | e
    · exact e ▸ base v
    · exact .cons e (base v)
    · exact .cons e (base v)
  obtain ⟨v,miss⟩ := Classical.not_forall.mp (fun each => absent ⟨x,sx,each⟩)
  have rank := strict_box_mass small (bx v) miss
  have reduced := cover_one_on_same_variables G same (Finset.filter_subset ..) one
  have alt := (below N U rank inj ess closed cyc irred root reduced crucial).2
  have keep := (G.solution ns).2
  rw [same] at keep
  exact local_crucial_alternative_impossible cyc closed B U base steps ⟨x,keep,bx⟩ crucial alt

end ZhukCSP.Simplified
