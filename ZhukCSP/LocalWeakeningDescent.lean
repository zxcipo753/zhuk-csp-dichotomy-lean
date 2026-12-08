import ZhukCSP.RelativeLocalPinBoxes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- In structural Case 1 of 41, safety for each one-row weakening provides
a witness in the smaller BA or central box for that very row. -/
theorem local_descent_crucial (inj : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (rows : ∀ r, ∃ t, (net r).Valid S.domains t)
    (B U : ∀ v, Subalg (domainAlg S.special v)) (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (steps : ∀ v, U v = B v ∨ Step (.localStep .ba) (U v) (B v) ∨ Step (.localStep .central) (U v) (B v))
    (red : OneConsistent net (boxDomains S.domains (fun v => (U v).elts)))
    (crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts})
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (U v).elts} := by
  classical
  have sub (v) : (U v).elts ⊆ (B v).elts := by
    rcases steps v with e | ⟨_,h⟩ | ⟨_,h⟩
    · exact e ▸ Set.Subset.rfl
    · exact h.1.subset
    · exact h.1.subset
  refine ⟨fun ⟨x,ux,sx⟩ => crucial.1 ⟨x,fun v => sub v (ux v),sx⟩,fun r => ?_⟩
  let N := Function.update net r ((net r).cover S.op)
  have atRow : N r = (net r).cover S.op := Function.update_self ..
  have away (j) (e : j ≠ r) : N j = net j := Function.update_of_ne e ..
  let G : ExpandedCover net S.domains N S.domains := {
    parent := id, domain := fun _ _ => Iff.rfl, row := fun k => by
      by_cases e : k = r
      · subst k; rw [atRow]; exact .weak r id (fun _ => rfl) (fun _ _ h => h) (fun t h => (net r).valid_cover S.op h)
      · rw [away k e]; exact .weak k id (fun _ => rfl) (fun _ _ h => h) (fun _ h => h) }
  have normalized (j) : Function.Injective (N j).scope := by
    by_cases e : j = r
    · subst j; rw [atRow]; exact inj r
    · rw [away j e]; exact inj j
  have closed (j) : (N j).CompatibleOn S.domains S.op := by
    by_cases e : j=r
    · subst j; rw [atRow]; exact (net r).compatible_onScope (relationCover_closed _ _)
    · rw [away j e]; exact cl j
  obtain ⟨x,bx,other,weak⟩ := crucial.2 r
  have parent (j) : (N j).Satisfied x.values := by
    by_cases e : j = r
    · subst j; rwa [atRow]
    · rw [away j e]; exact other j e
  obtain ⟨s,hs,us⟩ := ranked_local_safety normalized closed (G.cycleConsistent cc)
    (G.irreducible cc irr (fun v => ⟨_,(x v).property⟩) rows) B U base steps
    (cover_one_on_same_variables G rfl (Finset.filter_subset ..) red) ⟨x,parent,bx⟩ below
  exact ⟨s,us,fun j e => away j e ▸ hs j,atRow ▸ hs r⟩

end ZhukCSP.Simplified
