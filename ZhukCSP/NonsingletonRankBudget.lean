import ZhukCSP.SingletonRankCompression

namespace ZhukCSP

noncomputable def nonsingletonSubdomains [Fintype V] [Fintype A] (D : Domains V A) :=
  (subdomainShapes D).filter (fun Q => 1 < Q.card)

/-- The exterior uses the ordinary shape rank. The interior can discard
singleton shapes and needs at most the indicated set of larger subdomains. -/
noncomputable def replacementRank [Fintype V] [Fintype A] (D : Domains V A) : Nat :=
  max (shapeRank (domainShapes D)) (shapeRank (nonsingletonSubdomains D))

theorem replacementRank_le_all [Fintype V] [Fintype A] (D : Domains V A) :
    replacementRank D ≤ shapeRank (subdomainShapes D) :=
  max_le (shapeRank_le_subdomains id (fun _ _ h => h)) (shapeRank_mono (Finset.filter_subset ..))

theorem replacementRank_eq_of_at_most_two [Fintype V] [Fintype A] (D : Domains V A)
    (two : ∀ i, (rawDomain D i).card ≤ 2) : replacementRank D = shapeRank (domainShapes D) := by
  classical
  apply Nat.max_eq_left
  apply shapeRank_mono
  intro Q h
  obtain ⟨sub,large⟩ := Finset.mem_filter.mp h
  obtain ⟨v,hv⟩ := mem_subdomainShapes.mp sub
  have eqn := Finset.eq_of_subset_of_card_le hv (le_trans (two v) large)
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,eqn.symm⟩

theorem subdomainShapes_onVars [Fintype W] [Fintype V] [Fintype A] (f : W → V) (D : Domains V A) :
    subdomainShapes (variableDomains f D) ⊆ subdomainShapes D := by
  intro Q h
  obtain ⟨i,hi⟩ := mem_subdomainShapes.mp h
  exact mem_subdomainShapes.mpr ⟨f i,fun _ ha => mem_rawDomain.mpr (mem_variableDomains.mp (mem_rawDomain.mp (hi ha)))⟩

theorem replacementRank_onVars [Fintype V] [Fintype W] [Fintype A] (f : W → V) (D : Domains V A) :
    replacementRank (variableDomains f D) ≤ replacementRank D := by
  classical
  apply max_le_max (shapeRank_cover_le (StrategyStage.variableCover f D)) (shapeRank_mono ?_)
  intro Q h
  obtain ⟨sub,large⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨subdomainShapes_onVars f D sub,large⟩

namespace StrategyStage

variable {V J L A : Type} [Fintype V] [Fintype L] [Fintype A]
    {N : J → Table V A} {U : L → Table V A} {O I : Set V} [Fintype O] [Fintype I]
    {P S : StrategyStage V A m}

theorem interior_pairs_of_nonsingleton_budget {w} (uniform : P.InducedBy w)
    {bound} (safe : SafeRestrictionBelow A m bound) (small : shapeRank (nonsingletonSubdomains S.domains) < bound) :
    InteriorPairCondition N U O I P S bound := by
  classical
  intro T hist _ K E kind elig red _
  have sd := hist.projected.toPrefix.last.1
  obtain ⟨t,ht,fit⟩ := sd.1
  have onto : SolutionsSubdirect U T.domains := by
    intro i a ha
    obtain ⟨z,hz,fz,e⟩ := sd.2 i ⟨a,ha⟩
    exact ⟨z,⟨fz,hz⟩,e⟩
  have nl : K ≠ .linear := by rcases kind with rfl | rfl <;> intro same <;> cases same
  obtain ⟨s,hs⟩ := subdirect_hit_of_nonsingleton_shapes nl elig (fun r => hist.joint.last.2.2 (.inr r)) onto
    ⟨t,fit,ht⟩ (sum_reduction_right red) (hist.joint.inside.inducedBy uniform) safe small (fun v nontriv => by
      obtain ⟨a,b,ne⟩ := (not_subsingleton_iff_nontrivial.mp nontriv).exists_pair_ne
      exact Finset.mem_filter.mpr ⟨mem_subdomainShapes.mpr ⟨v,fun _ h =>
        mem_rawDomain.mpr (hist.projected.toPrefix.inside.subset (mem_rawDomain.mp h))⟩,
        Finset.one_lt_card.mpr ⟨a.val,mem_rawDomain.mpr a.property,b.val,mem_rawDomain.mpr b.property,fun e => ne (Subtype.ext e)⟩⟩)
  exact solution_pairHits red.subset hs

end StrategyStage

open StrategyStage in
theorem CornerNetwork.replacement_of_rank_budget {J L X H A : Type}
    [Fintype J] [Fintype L] [Fintype X] [Fintype H] [Fintype A]
    {N : J → Table X A} {U : L → Table (X ⊕ H) A} {P S : StrategyStage (X ⊕ H) A m} (cut : Set X)
    (p : Prefix (OneOn (base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (base N U) P.domains) (irr : Irreducible (base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : SolutionsSubdirect U S.domains)
    {bound} (safe : SafeRestrictionBelow A m bound) (small : replacementRank S.domains < bound) :
    (∃ s, NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) ↔
      ∃ t, NetworkSolution (base N U) S.domains t := by
  let _ : Fintype (exterior X H) := Fintype.ofFinite _
  let _ : Fintype (interior X H) := Fintype.ofFinite _
  apply replacement_of_interior_pairs cut p hist cc irr uniform sd safe ((Nat.le_max_left ..).trans_lt small)
  apply interior_pairs_of_nonsingleton_budget (onVars_induced _ uniform) safe
  exact (Nat.le_max_right ..).trans_lt ((replacementRank_onVars _ S.domains).trans_lt small)

end ZhukCSP
