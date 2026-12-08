import ZhukCSP.NonsingletonRankBudget

namespace ZhukCSP

/-- Every new shape is paid for by a strictly larger lost shape. Taking
the largest lost shape gives the comparison even for unrelated variables. -/
theorem shapeRank_le_of_larger_lost [Fintype A] {D E : Finset (Finset A)}
    (account : ∀ Q ∈ E, Q ∉ D → ∃ P ∈ D, P ∉ E ∧ Q.card < P.card) :
    shapeRank E ≤ shapeRank D := by
  classical
  by_cases sub : E ⊆ D
  · exact shapeRank_mono sub
  obtain ⟨Q,hq,nq⟩ := Finset.not_subset.mp sub
  obtain ⟨P,hp,miss,_⟩ := account Q hq nq
  obtain ⟨R,hr,maximal⟩ := (D \ E).exists_max_image Finset.card ⟨P,Finset.mem_sdiff.mpr ⟨hp,miss⟩⟩
  apply (shapeRank_drop (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2 ?_).le
  intro Z hz newShape
  obtain ⟨T,ht,gone,lt⟩ := account Z hz newShape
  exact lt.trans_le (maximal T (Finset.mem_sdiff.mpr ⟨ht,gone⟩))

namespace StrategyStage

variable {V A : Type} [Fintype V] [Fintype A] {S T : StrategyStage V A m}

/-- A retained initial fiber is available somewhere as a current algebra
mapping onto the current fiber at this variable. Lost shapes need no map. -/
def RepresentsRetained (S T : StrategyStage V A m) : Prop :=
  ∀ v, rawDomain S.domains v ∈ domainShapes T.domains →
    ∃ u, rawDomain T.domains u = rawDomain S.domains v ∧
      ∃ g : DomainAt T.domains u → DomainAt T.domains v, Function.Surjective g ∧
        AlgHom (singleAlg (T.op u)) (singleAlg (T.op v)) g

/-- Choose a current representative for each retained shape. A variable
whose old shape disappeared represents itself. This presentation of the
interior has at most its initial rank. -/
theorem retained_presentation (inc : T.domains ⊆ S.domains) (rep : RepresentsRetained S T) :
    ∃ f : V → V, Nonempty (DomainSurjections (onVars f T) T) ∧
      shapeRank (domainShapes (onVars f T).domains) ≤ shapeRank (domainShapes S.domains) := by
  classical
  let f (v : V) := if h : rawDomain S.domains v ∈ domainShapes T.domains then (rep v h).choose else v
  have raw (v) : rawDomain (onVars f T).domains v = rawDomain T.domains (f v) := by
    ext a; exact mem_rawDomain.trans (mem_variableDomains.trans mem_rawDomain.symm)
  have stayed (v) (h : rawDomain S.domains v ∈ domainShapes T.domains) :
      rawDomain (onVars f T).domains v = rawDomain S.domains v := by
    rw [raw]; simpa only [f,dite_eq_left h] using (rep v h).choose_spec.1
  have sur (v) : ∃ g : DomainAt (onVars f T).domains v → DomainAt T.domains v,
      Function.Surjective g ∧ AlgHom (singleAlg ((onVars f T).op v)) (singleAlg (T.op v)) g := by
    let e := (variableCover f T.domains).domainEquiv (S := T) v
    suffices ∃ h : DomainAt T.domains (f v) → DomainAt T.domains v,
        Function.Surjective h ∧ AlgHom (singleAlg (T.op (f v))) (singleAlg (T.op v)) h by
      obtain ⟨g,onto,hom⟩ := this
      exact ⟨g ∘ e,onto.comp e.surjective,fun s t => hom s (e ∘ t)⟩
    by_cases hv : rawDomain S.domains v ∈ domainShapes T.domains
    · rw [show f v = (rep v hv).choose from dite_eq_left hv]
      exact (rep v hv).choose_spec.2
    · rw [show f v = v from dite_eq_right hv]
      exact ⟨id,Function.surjective_id,fun _ _ => rfl⟩
  choose g onto hom using sur
  refine ⟨f,⟨⟨g,onto,hom⟩⟩,shapeRank_le_of_larger_lost ?_⟩
  intro Q hQ newShape
  obtain ⟨v,_,eqn⟩ := Finset.mem_image.mp hQ
  change rawDomain (onVars f T).domains v = Q at eqn
  have old : rawDomain S.domains v ∈ domainShapes S.domains := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have lost : rawDomain S.domains v ∉ domainShapes T.domains := fun h => newShape ((eqn.symm.trans (stayed v h)).symm ▸ old)
  have now : rawDomain T.domains v = Q := by
    simpa only [raw,f,dite_eq_right lost] using eqn
  have sub : rawDomain T.domains v ⊆ rawDomain S.domains v := fun _ h => mem_rawDomain.mpr (inc (mem_rawDomain.mp h))
  refine ⟨_,old,fun h => lost (domainShapes_cover_subset (variableCover f T.domains) h),?_⟩
  rw [← now]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun h => newShape ((h.symm.trans now) ▸ old)⟩)

end StrategyStage
end ZhukCSP
