import ZhukCSP.CopyFamilyCuts
import ZhukCSP.NonsingletonRankBudget

namespace ZhukCSP

namespace CopyFamily

open StrategyStage
variable {K J L B H A : Type} [Fintype K] [Fintype J] [Fintype L] [Fintype B] [Fintype H] [Fintype A]
    {N : J → Table B A} {U : L → Table (B ⊕ H) A} {P S : StrategyStage (B ⊕ H) A m}

noncomputable local instance (F : CopyFormula B) : Fintype F.Row := Fintype.ofFinite _
noncomputable local instance (F : CopyFormula B) : Fintype (F.Aux H) := Fintype.ofFinite _

/-- Eliminate a failed cut in one member of a separating family. The
application of 9.9 is to its literal copied network, with the other
formulas and the exterior tables present in the same CSP. -/
theorem repair_family_cut (G : K → CopyFormula B) (F : CopyFormula B) (cut : Set B)
    (p : Prefix (OneOn (CornerNetwork.base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (CornerNetwork.base N U) P.domains) (irr : Irreducible (CornerNetwork.base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : S.SubdirectAt id (assignmentRows U))
    {bound} (safe : SafeRestrictionBelow A m bound) (size : replacementRank S.domains < bound)
    {a : (i : B) → DomainAt S.domains (.inl i)} (out : ∀ j, (N j).Satisfied (fun i => (a i).val))
    (rest : ∀ k, a ∈ (G k).defines (boundaryRelation U S.domains))
    (corner : a ∈ cornerExtension cut (F.defines (boundaryRelation U S.domains))) :
    ∃ b : (i : B) → DomainAt S.domains (.inl i), (∀ j, (N j).Satisfied (fun i => (b i).val)) ∧
      b ∈ F.defines (boundaryRelation U S.domains) ∧ ∀ k, b ∈ (G k).defines (boundaryRelation U S.domains) := by
  classical
  let R := familyRows G F N U
  let f := parent (H := H) G F
  let E := variableDomains f S.domains
  have dom (v : All G F H) (c : A) : (v,c) ∈ E ↔ (f v,c) ∈ S.domains := mem_variableDomains
  obtain ⟨x,orig,other⟩ := realize_others (U := U) dom
    (fun v => by obtain ⟨c,hc⟩ := p.last.2.1 v; exact ⟨⟨c,hc⟩⟩) a out rest
  have hit := lift_corner (U := U) dom cut x (orig.symm ▸ corner)
  obtain ⟨z,hz⟩ := CornerNetwork.replaced_of_corner (liftedCut G cut) other hit
  have sub : SolutionsSubdirect U S.domains := by
    intro i b hb; obtain ⟨s,hs,fit,e⟩ := sd.2 i ⟨b,hb⟩; exact ⟨s,⟨fit,hs⟩,e⟩
  obtain ⟨s,hu,fit⟩ := sd.1
  have rows (j : J ⊕ L) : ∃ t, (CornerNetwork.base N U j).Valid P.domains t := by
    cases j with
    | inl j =>
      let t := (fun i => (a i).val) ∘ (N j).scope
      exact ⟨t,out j,fun i => p.inside.subset (a _).property,fun i k eqn =>
        congrArg (fun i => (a i).val) (Sum.inl.inj eqn)⟩
    | inr j => exact ⟨s ∘ (U j).scope,hu j,fun _ => p.inside.subset (fit _),fun _ _ e => congrArg s e⟩
  let C := R.covering P.domains
  have innerSD := ((chosenRows G F U).covering S.domains).solutions_subdirect sub
  have size' := (replacementRank_onVars f S.domains).trans_lt size
  obtain ⟨t,ht⟩ := (CornerNetwork.replacement_of_rank_budget (liftedCut G cut)
    (R.liftPrefix p) (hist.onVars f) (C.cycleConsistent cc) (C.irreducible cc irr p.first.2.1 rows)
    (onVars_induced f uniform) innerSD safe size').mp ⟨z,hz⟩
  exact extract_family dom ht

end CopyFamily
end ZhukCSP
