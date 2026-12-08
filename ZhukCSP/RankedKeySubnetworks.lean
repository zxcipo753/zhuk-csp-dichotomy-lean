import ZhukCSP.MinimalCoverStages
import ZhukCSP.SeparatingNetworks

namespace ZhukCSP

theorem ExpandedCover.solutions_subdirect {N : J → Table V A} {U : L → Table W A} {D E}
    (F : ExpandedCover N D U E) (sd : SolutionsSubdirect N D) : SolutionsSubdirect U E := by
  intro v a ha
  obtain ⟨s,hs,e⟩ := sd (F.parent v) a ((F.domain v a).mp ha)
  exact ⟨s ∘ F.parent,F.solution hs,e⟩

theorem CopyFormula.restricted_eq [Fintype I] [Fintype H] [Fintype A] (F : CopyFormula I)
    (net : J → Table (I ⊕ H) A) {D E : Domains (I ⊕ H) A} (le : E ⊆ D) :
    (F.covering net D).restrictedDomains E = F.domains E := by
  ext ⟨v,a⟩
  exact ((F.covering net D).mem_restrictedDomains le v a).trans (F.mem_domains v a).symm

noncomputable local instance {I H : Type} [Finite I] [Finite H] (F : CopyFormula I) : Fintype (F.Var H) :=
  Fintype.ofFinite _

/-- The 9.5 separating family below the ambient rank. Every member is a
literal covered subnetwork with a minimal lifted step and a strictly
smaller terminal rank. Its full solution set is subdirect, including at
fresh private variables. A failed cut gives a single exterior witness
satisfying the other members and the selected three-copy replacement. -/
theorem separating_key_subnetworks_below [Fintype I] [Fintype H] [Fintype A]
    (net : J → Table (I ⊕ H) A) (S : StrategyStage (I ⊕ H) A m) {E}
    (r : S.MinimalDomainStep E) {bound} (less : shapeRank (domainShapes E) < bound)
    (outside : Set ((i : I) → DomainAt E (.inl i))) (sd : SolutionsSubdirect net E)
    (live : outside.Nonempty) (bad : Disjoint outside (boundaryRelation net E)) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (form : K → CopyFormula I),
      let Q := fun k => (form k).defines (boundaryRelation net E)
      (¬ ∃ x ∈ outside, ∀ k, x ∈ Q k) ∧ ∀ k,
        let G := (form k).covering net S.domains
        Nonempty (G.stage.MinimalDomainStep ((form k).domains E)) ∧
        SolutionsSubdirect ((form k).network net) ((form k).domains E) ∧
        shapeRank (domainShapes ((form k).domains E)) < bound ∧
        CoordinateSubdirect (Q k) ∧ ∃ a ∈ outside, KeyTuple (Q k) a ∧
          (∀ l, l ≠ k → a ∈ Q l) ∧ ∀ cut, ¬ cornerExtension cut (Q k) ⊆ Q k → a ∈ cornerExtension cut (Q k) := by
  have dir : CoordinateSubdirect (boundaryRelation net E) := by
    intro i b
    obtain ⟨x,hx,e⟩ := sd (.inl i) b.val b.property
    exact ⟨fun j => ⟨x (.inl j),hx.1 _⟩,(boundaryRelation_iff _).mpr ⟨x,hx,fun _ => rfl⟩,Subtype.ext e⟩
  obtain ⟨K,fin,ne,F,none,each⟩ := separating_key_subnetworks net E outside dir live bad
  refine ⟨K,fin,ne,F,none,fun k => ?_⟩
  obtain ⟨sub,_,a,ha,key,others,corners⟩ := each k
  let G := (F k).covering net S.domains
  have eqn := (F k).restricted_eq net r.subset
  have rank := (shapeRank_cover_le ((F k).covering net E)).trans_lt less
  exact ⟨eqn ▸ ⟨G.minimalStep r⟩,((F k).covering net E).solutions_subdirect sd,
    rank,sub,a,ha,key,others,corners⟩

end ZhukCSP
