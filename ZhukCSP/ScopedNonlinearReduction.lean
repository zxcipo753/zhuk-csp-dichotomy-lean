import ZhukCSP.ExteriorStrategy

namespace ZhukCSP.StrategyStage

variable {V J A : Type} [Fintype A] {O : Set V} [Fintype O] {N : J → Table V A}
    {S : StrategyStage V A m} {E : Domains V A}

theorem onVars_pcStage {W : Type} [Fintype W] (f : W → V) (h : PCStage S.op) :
    PCStage (onVars f S).op := by
  let e (i : W) := (variableCover f S.domains).domainEquiv (S := S) i
  have hom (i : W) : AlgHom (singleAlg (S.op (f i))) (singleAlg ((onVars f S).op i)) (e i).symm :=
    fun _ _ => rfl
  have lift (i : W) (B : Set (DomainAt (onVars f S).domains i)) (ne : B.Nonempty) :
      ((e i).symm ⁻¹' B).Nonempty := by obtain ⟨a,ha⟩ := ne; exact ⟨e i a,ha⟩
  have back (i : W) (B : Set (DomainAt (onVars f S).domains i)) (full : (e i).symm ⁻¹' B = Set.univ) :
      B = Set.univ := Set.eq_univ_iff_forall.mpr (fun a => Set.eq_univ_iff_forall.mp full (e i a))
  exact ⟨fun i B abs ne => back i B (h.1 (f i) _ (preimage_absorbs (hom i) abs) (lift i B ne)),
    fun i B c ne => back i B (h.2 (f i) _ (central_preimage (S.special _) (hom i) (e i).symm.surjective c)
      (lift i B ne))⟩

theorem scope_reduction (used : ∀ r i, (N r).scope i ∈ O) {K : StrategyKind (m+2)}
    (red : StrategyReduction N S.domains (fun v => K.Block (S.op v)) E) :
    StrategyReduction (scopeNetwork used) (onVars Subtype.val S).domains
      (fun v => K.Block ((onVars Subtype.val S).op v)) (variableDomains Subtype.val E) := by
  classical
  let Z := onVars (Subtype.val : O → V) S
  refine ⟨fun _ h => mem_variableDomains.mpr (red.subset (mem_variableDomains.mp h)),
    (scopeCover used E).oneConsistent red.one,fun v => ?_,fun v => ?_⟩
  · obtain ⟨a,ha⟩ := red.inhabited v.val
    exact ⟨a,mem_variableDomains.mpr ha⟩
  · let e := (variableCover (Subtype.val : O → V) S.domains).domainEquiv (S := S) v
    have hom : AlgHom (singleAlg (Z.op v)) (singleAlg (S.op v.val)) e := fun _ _ => rfl
    obtain ⟨a,ha⟩ := red.fiber_nonempty v.val
    let _ : Nonempty (DomainAt S.domains v.val) := ⟨a⟩
    have full : IsCentral (S.op v.val) (Set.range e) :=
      (Set.range_eq_univ.mpr e.surjective) ▸ central_univ (S.special _)
    have eqn : domainFiber Z.domains (variableDomains Subtype.val E) v =
        e ⁻¹' domainFiber S.domains E v.val :=
      Set.ext fun b => mem_variableDomains
    change K.Block (Z.op v) (domainFiber Z.domains (variableDomains Subtype.val E) v)
    rw [eqn]
    exact K.trace (L := .central) (S.special _) (Z.special _) hom full (red.typed v.val) ⟨e.symm a,ha⟩

/-- The exterior call of 9.7 is on the variables of its own network. The
upper bound thus applies also after nonminimal private affine projections. -/
theorem scope_safe_restrict [Fintype J] (used : ∀ r i, (N r).scope i ∈ O)
    {w} (uniform : S.InducedBy w) (cl : ∀ r, (N r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent (scopeNetwork used) (variableDomains Subtype.val S.domains))
    (irr : Irreducible (scopeNetwork used) (variableDomains Subtype.val S.domains))
    {K : StrategyKind (m+2)} (nl : K ≠ .linear) (eligible : K = .pc → PCStage S.op)
    (red : StrategyReduction N S.domains (fun v => K.Block (S.op v)) E)
    (sat : ∃ s, NetworkSolution N S.domains s)
    (safe : SafeRestrictionAt A m (shapeRank (domainShapes (variableDomains (Subtype.val : O → V) S.domains)))) :
    ∃ t, NetworkSolution N E t := by
  obtain ⟨s,hs⟩ := sat
  have hit := safe (scopeNetwork used) (onVars Subtype.val S) rfl (onVars_induced _ uniform)
    (scope_compatible used cl) cc irr K nl (fun h => onVars_pcStage _ (eligible h))
    (scope_reduction used red) ⟨_,(scopeCover used _).solution hs⟩
  exact (scope_solution_iff used red.inhabited).mp hit

end ZhukCSP.StrategyStage
