import ZhukCSP.SubnetworkReplacement

namespace ZhukCSP

/-- All possible nonempty or empty subdomains of the initial fibers.
This bound counts each possible shape once, independently of copy counts. -/
noncomputable def subdomainShapes [Fintype V] [Fintype A] (D : Domains V A) : Finset (Finset A) := by
  classical exact (domainShapes D).biUnion Finset.powerset

theorem shapeRank_mono [Fintype A] {U V : Finset (Finset A)} (h : U ⊆ V) :
    shapeRank U ≤ shapeRank V := Finset.sum_le_sum_of_subset h

theorem mem_subdomainShapes [Fintype V] [Fintype A] {D : Domains V A} {T : Finset A} :
    T ∈ subdomainShapes D ↔ ∃ v, T ⊆ rawDomain D v := by
  classical
  simp [subdomainShapes,domainShapes,rawDomain]

theorem shapeRank_le_subdomains [Fintype V] [Fintype W] [Fintype A] {D : Domains V A} {E : Domains W A}
    (f : W → V) (le : ∀ v a, (v,a) ∈ E → (f v,a) ∈ D) :
    shapeRank (domainShapes E) ≤ shapeRank (subdomainShapes D) := by
  classical
  apply shapeRank_mono
  intro T ht
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
  exact mem_subdomainShapes.mpr ⟨f v,fun _ ha => mem_rawDomain.mpr (le v _ (mem_rawDomain.mp ha))⟩

theorem subdomainShapes_below_lost [Fintype A] [Fintype V] [Fintype W] {D : Domains V A} {E : Domains W A}
    (v : V) (smaller : ∀ k, (rawDomain E k).card < (rawDomain D v).card) :
    shapeRank (subdomainShapes E) < shapeRank (domainShapes D) := by
  classical
  have h (Q) (hq : Q ∈ subdomainShapes E) : Q.card < (rawDomain D v).card := by
    obtain ⟨i,hi⟩ := mem_subdomainShapes.mp hq
    exact (Finset.card_le_card hi).trans_lt (smaller i)
  apply shapeRank_drop (T := rawDomain D v) (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
    (fun hh => Nat.lt_irrefl _ (h _ hh)) (fun Q hQ _ => h Q hQ)

namespace CornerNetwork

open StrategyStage
variable {J L X H A : Type} [Fintype J] [Fintype L] [Fintype X] [Fintype H] [Fintype A]
    {N : J → Table X A} {U : L → Table (X ⊕ H) A} {P S : StrategyStage (X ⊕ H) A m}
noncomputable local instance : Fintype (exterior X H) := Fintype.ofFinite _
noncomputable local instance : Fintype (interior X H) := Fintype.ofFinite _

/-- 9.9 for arbitrary subnetworks, conditional only on 9.7 through the
initial subdomain bound. The number of copied private variables is unrestricted. -/
theorem replacement_of_subdomain_safety (cut : Set X)
    (p : Prefix (OneOn (base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (base N U) P.domains) (irr : Irreducible (base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : SolutionsSubdirect U S.domains)
    {bound} (safe : SafeRestrictionBelow A m bound) (small : shapeRank (subdomainShapes S.domains) < bound) :
    (∃ s, NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) ↔
      ∃ t, NetworkSolution (base N U) S.domains t := by
  apply replacement_of_interior_pairs cut p hist cc irr uniform sd safe
    ((shapeRank_le_subdomains id (fun _ _ h => h)).trans_lt small)
  intro T h high
  have le := h.projected.toPrefix.inside.subset
  have boundI := shapeRank_le_subdomains (D := S.domains)
    (fun i : interior X H => parent i.val) (E := variableDomains Subtype.val T.domains)
    (fun _ _ ha => mem_variableDomains.mp (le (mem_variableDomains.mp ha)))
  exact (Nat.not_lt_of_ge high (boundI.trans_lt small)).elim

/-- When the original interior domains are pairwise distinct, only the
ordinary starting rank and smaller ranks are used, even if projections split. -/
theorem replacement_of_distinct_domains (cut : Set X)
    (p : Prefix (OneOn (base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (base N U) P.domains) (irr : Irreducible (base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : SolutionsSubdirect U S.domains)
    (distinct : Function.Injective (rawDomain S.domains))
    {bound} (safe : SafeRestrictionBelow A m bound) (small : shapeRank (domainShapes S.domains) < bound) :
    (∃ s, NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) ↔
      ∃ t, NetworkSolution (base N U) S.domains t := by
  apply replacement_of_interior_pairs cut p hist cc irr uniform sd safe small
  have orig (v : interior X H) : original (parent v.val) = v.val := by
    rcases v with ⟨⟨b,x⟩ | ⟨o,h⟩,mem⟩
    · change b = false at mem; subst b; rfl
    · change o = none at mem; subst o; rfl
  let Z := onVars (parent : Var X H → X ⊕ H) S
  let f := (Subtype.val : interior X H → Var X H)
  have eqn (v : interior X H) : rawDomain (variableDomains f Z.domains) v = rawDomain S.domains (parent v.val) := by
    ext a; exact mem_rawDomain.trans (mem_variableDomains.trans (mem_variableDomains.trans mem_rawDomain.symm))
  apply interior_pairs_of_distinct _ (((onVars_rank_le (S := Z) f).trans (onVars_rank_le parent)).trans_lt small)
  intro i j h
  exact Subtype.ext ((orig i).symm.trans ((congrArg original (distinct ((eqn i).symm.trans (h.trans (eqn j))))).trans (orig j)))

end CornerNetwork
end ZhukCSP
