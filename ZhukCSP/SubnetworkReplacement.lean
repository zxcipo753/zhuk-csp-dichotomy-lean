import ZhukCSP.LiteralCornerWitness
import ZhukCSP.InteriorRankBounds

namespace ZhukCSP.CornerNetwork

open StrategyStage

variable {J L X H A : Type} [Fintype J] [Fintype L] [Fintype X] [Fintype H] [Fintype A]
    {N : J → Table X A} {U : L → Table (X ⊕ H) A} {P S : StrategyStage (X ⊕ H) A m}
noncomputable local instance : Fintype (exterior X H) := Fintype.ofFinite _
noncomputable local instance : Fintype (interior X H) := Fintype.ofFinite _

omit [Fintype J] [Fintype L] in
theorem copy_solution {cut} (j : Fin 3) {D : Domains (X ⊕ H) A} {s}
    (sol : NetworkSolution (replaced N U cut) (variableDomains parent D) s) :
    NetworkSolution U D (s ∘ copySite cut j) := by
  refine ⟨fun v => ?_,fun r => sol.2 (.inr (j,r))⟩
  have hv := mem_variableDomains.mp (sol.1 (copySite cut j v))
  rwa [parent_copy] at hv

/-- Subnetwork replacement for literal three-copy formulas. The original
prefix and its minimality are hypotheses on the base instance, before any
copying. Pair feasibility is used only beyond the specified rank bound. -/
theorem replacement_of_interior_pairs (cut : Set X)
    (p : Prefix (OneOn (base N U)) P S) (hist : MinimalHistory P S)
    (cc : CycleConsistent (base N U) P.domains) (irr : Irreducible (base N U) P.domains)
    {w} (uniform : P.InducedBy w) (sd : SolutionsSubdirect U S.domains)
    {bound} (safe : SafeRestrictionBelow A m bound) (small : shapeRank (domainShapes S.domains) < bound)
    (pairs : InteriorPairCondition (replaced N U cut) (old U) (exterior X H) (interior X H)
      (onVars parent P) (onVars parent S) bound) :
    (∃ s, NetworkSolution (replaced N U cut) (variableDomains parent S.domains) s) ↔
      ∃ t, NetworkSolution (base N U) S.domains t := by
  classical
  constructor
  · rintro ⟨s,sol⟩
    let use := exterior_columns N U cut
    let cov := (replacedRows N U cut).covering P.domains
    let C := cov.comp (scopeCover use (variableDomains parent P.domains))
    have extS := (scopeCover use (variableDomains parent S.domains)).solution sol
    have intS := copy_solution 1 sol
    have solRows (r : J ⊕ L) : ∃ t, (base N U r).Valid P.domains t := by
      cases r with
      | inl j =>
        let a (x : X) := s (original (.inl x))
        exact ⟨a ∘ (N j).scope,sol.2 (.inl j),fun i => p.inside.subset ((mem_variableDomains (f := parent) (v := original (.inl ((N j).scope i)))).mp (sol.1 _)),
          fun _ _ e => congrArg (s ∘ original) e⟩
      | inr j =>
        exact ⟨(s ∘ copySite cut 1) ∘ (U j).scope,intS.2 j,fun i => p.inside.subset (intS.1 _),
          fun _ _ e => congrArg (s ∘ copySite cut 1) e⟩
    have start := (jointRows N U cut).liftPrefix p
    have extHist := (hist.onVars (parent : Var X H → X ⊕ H)).onVars (Subtype.val : exterior X H → Var X H)
    have cl := (replacedRows N U cut).compatible p.first.2.2
    have extCC := extHist.inherits (scope_compatible use cl) (C.cycleConsistent cc)
      (C.irreducible cc irr p.first.2.1 solRows) extS
    have onto := ((oldRows U).covering S.domains).solutions_subdirect sd
    have ihit := ((oldRows U).covering S.domains).solution intS
    have init := JointHistory.start (O := exterior X H) start (show (onVars parent S).SubdirectAt id (assignmentRows (old U)) from
      ⟨⟨_,ihit.2,ihit.1⟩,fun i a => by
        obtain ⟨z,hz,e⟩ := onto i a.val a.property; exact ⟨z,hz.2,hz.1,e⟩⟩) ⟨s,sol⟩
    have smallO := (onVars_rank_le (S := onVars parent S) (Subtype.val : exterior X H → Var X H)).trans
      (onVars_rank_le (S := S) (parent : Var X H → X ⊕ H))
    obtain ⟨z,hz⟩ := joint_corner_descent use (interior_columns U) start
      (((jointRows N U cut).covering _).cycleConsistent cc) (onVars_induced parent uniform) extCC.1 extCC.2
      (exterior_corner S cut) safe (smallO.trans_lt small) pairs init
    exact ⟨_,restore N U hz⟩
  · rintro ⟨s,hs⟩
    exact ⟨_,((replacedRows N U cut).covering S.domains).solution hs⟩

end ZhukCSP.CornerNetwork
