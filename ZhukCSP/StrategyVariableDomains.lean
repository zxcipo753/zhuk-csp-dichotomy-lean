import ZhukCSP.MinimalCoverStages
import ZhukCSP.CrucialRowDescent

namespace ZhukCSP

/-- Domain sets pulled back to the variables actually used on one side of a cut. -/
noncomputable def variableDomains [Fintype W] [Fintype A] (f : W → V) (D : Domains V A) :
    Domains W A := by
  classical exact Finset.univ.filter (fun p => (f p.1,p.2) ∈ D)

theorem mem_variableDomains [Fintype W] [Fintype A] {f : W → V} {D : Domains V A} {v a} :
    (v,a) ∈ variableDomains f D ↔ (f v,a) ∈ D := by classical simp [variableDomains]

namespace StrategyStage

variable {V W A : Type} [Fintype W] [Fintype A] (f : W → V) {S T : StrategyStage V A m}

/-- The empty row family isolates the algebraic pullback in the cover API. -/
noncomputable def variableCover (D : Domains V A) :
    ExpandedCover (Empty.elim : Empty → Table V A) D
      (Empty.elim : Empty → Table W A) (variableDomains f D) :=
  ⟨f,fun _ _ => mem_variableDomains,fun j => nomatch j⟩

noncomputable def onVars (S : StrategyStage V A m) : StrategyStage W A m :=
  (variableCover f S.domains).stage (S := S)

theorem onVars_induced {w} (hw : S.InducedBy w) : (onVars f S).InducedBy w :=
  (variableCover f S.domains).stage_inducedBy hw

theorem Inside.onVars (h : T.Inside S) : (onVars f T).Inside (onVars f S) := by
  refine ⟨fun {p} hp => mem_variableDomains.mpr (h.subset (mem_variableDomains.mp hp)),?_⟩
  intro v _ x
  apply Subtype.ext
  exact congrArg (fun z : DomainAt S.domains (f v) => z.val) (h.hom (f v) () (fun i => ⟨(x i).val,mem_variableDomains.mp (x i).property⟩))

noncomputable def MinimalDomainStep.onVars {E} (r : S.MinimalDomainStep E) :
    (onVars f S).MinimalDomainStep (variableDomains f E) := by
  have eqn : (variableCover f S.domains).restrictedDomains E = variableDomains f E := by
    ext ⟨v,a⟩
    exact ((variableCover f S.domains).mem_restrictedDomains r.subset v a).trans mem_variableDomains.symm
  exact eqn ▸ (variableCover f S.domains).minimalStep r

theorem MinimalHistory.onVars (h : MinimalHistory S T) : MinimalHistory (onVars f S) (onVars f T) := by
  induction h with
  | nil => exact .nil _
  | cons r inc _ ih => exact .cons (r.onVars f) (inc.onVars f) ih

theorem onVars_rank_le [Fintype V] : shapeRank (domainShapes (onVars f S).domains) ≤
    shapeRank (domainShapes S.domains) := shapeRank_cover_le (variableCover f S.domains)

theorem MinimalDomainStep.rank_le [Fintype V] {E} (r : S.MinimalDomainStep E)
    {w} (hw : S.InducedBy w) : shapeRank (domainShapes E) ≤ shapeRank (domainShapes S.domains) := by
  rcases eq_or_lt_of_le r.subset with e | h
  · exact e ▸ le_rfl
  · exact (r.strict_rank h hw).le

end StrategyStage
end ZhukCSP
