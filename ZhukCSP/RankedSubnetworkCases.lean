import ZhukCSP.RectangularKeyFamily

namespace ZhukCSP

open StrategyStage

variable {J L B H A : Type} [Fintype J] [Fintype L] [Fintype B] [Fintype H] [Fintype A]
    {N : J → Table B A} {U : L → Table (B ⊕ H) A} {P S : StrategyStage (B ⊕ H) A m}

theorem CornerNetwork.ranked_replacement_at_most_two (cut : Set B)
    (p : Prefix (OneOn (base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (base N U) P.domains) (irr : Irreducible (base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : SolutionsSubdirect U S.domains)
    (two : ∀ i, (rawDomain S.domains i).card ≤ 2)
    (safe : SafeRestrictionBelow A m (shapeRank (domainShapes S.domains) + 1)) :
    (∃ s, NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) ↔
      ∃ t, NetworkSolution (base N U) S.domains t :=
  replacement_of_rank_budget cut p hist cc irr uniform sd safe
    ((replacementRank_eq_of_at_most_two _ two).trans_lt (Nat.lt_succ_self _))

omit [Fintype J] [Fintype L] in
theorem StrategyStage.MinimalDomainStep.smaller_of_common_shape {V : Type} [Fintype V]
    {Z : StrategyStage V A m} {E} (r : Z.MinimalDomainStep E) (proper : E ⊂ Z.domains)
    {w} (uniform : Z.InducedBy w) (v : V) (same : ∀ i, rawDomain Z.domains i = rawDomain Z.domains v) :
    ∀ i, (rawDomain E i).card < (rawDomain Z.domains v).card := by
  classical
  intro i
  have sub : rawDomain E i ⊆ rawDomain Z.domains v := (same i) ▸
    (show rawDomain E i ⊆ rawDomain Z.domains i from fun _ h => mem_rawDomain.mpr (r.subset (mem_rawDomain.mp h)))
  by_contra! ge
  have eqn := Finset.eq_of_subset_of_card_le sub ge
  have incl : domainShapes Z.domains ⊆ domainShapes E := by
    intro Q hQ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hQ
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eqn.trans (same j).symm⟩
  exact (Nat.not_lt_of_ge (shapeRank_mono incl)) (r.strict_rank proper uniform)

/-- Ordinary ranked 9.5 from a proper minimal step, for two-valued terminal
fibers or a common initial shape of any cardinality. -/
theorem ranked_rectangular_key_family
    (r : P.MinimalDomainStep S.domains) (proper : S.domains ⊂ P.domains) (sub : S.Inside P)
    (first : P.OneOn (CornerNetwork.base N U)) (one : OneConsistent (CornerNetwork.base N U) S.domains)
    (cc : CycleConsistent (CornerNetwork.base N U) P.domains) (irr : Irreducible (CornerNetwork.base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : S.SubdirectAt id (assignmentRows U))
    (ext : ∃ a : (i : B) → DomainAt S.domains (.inl i), ∀ j, (N j).Satisfied (fun i => (a i).val))
    (bad : ¬ ∃ s, NetworkSolution (CornerNetwork.base N U) S.domains s)
    (safe : SafeRestrictionBelow A m (shapeRank (domainShapes P.domains)))
    (small : (∀ i, (rawDomain S.domains i).card ≤ 2) ∨
      ∃ v, ∀ i, rawDomain P.domains i = rawDomain P.domains v) :
    RectangularKeyFamily N U S.domains := by
  have live (v) : ∃ a, (v,a) ∈ S.domains := by
    obtain ⟨a,ha⟩ := (r.minimal v).1.1; exact ⟨a.val,ha⟩
  have last : S.OneOn (CornerNetwork.base N U) := ⟨one,live,fun j => sub.table_closed (first.2.2 j)⟩
  let edge : Edge P S := ⟨sub,r.kind,fun v => (r.minimal v).1.2⟩
  have p : Prefix (OneOn (CornerNetwork.base N U)) P S := .cons first edge (.nil _ last)
  have hist : MinimalHistory P S := .cons r sub (.nil _)
  rcases small with two | ⟨v,same⟩
  · exact rectangular_key_family_of_subdomain_safety p hist cc irr uniform sd ext bad safe
      ((replacementRank_eq_of_at_most_two _ two).trans_lt (r.strict_rank proper uniform))
  · exact rectangular_key_family_below_lost_domain p hist cc irr uniform sd ext bad safe v
      (r.smaller_of_common_shape proper uniform v same)

end ZhukCSP
