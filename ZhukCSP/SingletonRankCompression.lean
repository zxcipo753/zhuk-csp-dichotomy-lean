import ZhukCSP.SurjectiveDomainReduction
import ZhukCSP.ReplacementRankBounds

namespace ZhukCSP.StrategyStage

variable {V A J : Type} [Fintype A] {T : StrategyStage V A m}

noncomputable def singletonSurjections [Fintype V] (f : V → V) (keep : ∀ v, f v = v ∨ Subsingleton (DomainAt T.domains v))
    (inh : ∀ v, Nonempty (DomainAt T.domains v)) : DomainSurjections (onVars f T) T := by
  classical
  have atVar (v) : ∃ g : DomainAt (onVars f T).domains v → DomainAt T.domains v,
      Function.Surjective g ∧ AlgHom (singleAlg ((onVars f T).op v)) (singleAlg (T.op v)) g := by
    let e := (variableCover f T.domains).domainEquiv (S := T) v
    rcases keep v with eqn | trivialDom
    · have transport (i j : V) (same : i = j) : ∃ k : DomainAt T.domains i → DomainAt T.domains j,
          Function.Surjective k ∧ AlgHom (singleAlg (T.op i)) (singleAlg (T.op j)) k := by
        subst j; exact ⟨id,Function.surjective_id,fun _ _ => rfl⟩
      obtain ⟨k,onto,hom⟩ := transport _ _ eqn
      exact ⟨k ∘ e,onto.comp e.surjective,fun s x => hom s (e ∘ x)⟩
    · let a := Classical.choice (inh v)
      exact ⟨fun _ => a,fun b => ⟨e.symm (Classical.choice (inh (f v))),trivialDom.elim _ b⟩,
        fun _ _ => trivialDom.elim _ _⟩
  choose g onto hom using atVar
  exact ⟨g,onto,hom⟩

/-- A singleton can be represented by any live current domain. Thus
singletons contribute nothing to the rank needed for a subdirect 9.7 call. -/
theorem subdirect_hit_of_nonsingleton_shapes [Fintype V] [Fintype J]
    {U : J → Table V A} {E} {K : StrategyKind (m+2)} (nl : K ≠ .linear) (elig : K = .pc → PCStage T.op)
    (cl : ∀ r, (U r).CompatibleOn T.domains T.op) (sd : SolutionsSubdirect U T.domains)
    (old : ∃ t, NetworkSolution U T.domains t)
    (red : StrategyReduction U T.domains (fun v => K.Block (T.op v)) E)
    {w} (uniform : T.InducedBy w) {bound} (safe : SafeRestrictionBelow A m bound)
    {shapes : Finset (Finset A)} (small : shapeRank shapes < bound)
    (keep : ∀ v, ¬ Subsingleton (DomainAt T.domains v) → rawDomain T.domains v ∈ shapes) :
    ∃ t, NetworkSolution U E t := by
  classical
  by_cases all : ∀ v, Subsingleton (DomainAt T.domains v)
  · obtain ⟨s,hs⟩ := old
    refine ⟨s,fun v => ?_,hs.2⟩
    obtain ⟨a,ha⟩ := red.inhabited v
    have e : a = s v := congrArg Subtype.val ((all v).elim ⟨a,red.subset ha⟩ ⟨s v,hs.1 v⟩)
    rwa [← e]
  obtain ⟨u,nu⟩ := Classical.not_forall.mp all
  let _ : Nonempty V := ⟨u⟩
  let f (v : V) := if Subsingleton (DomainAt T.domains v) then u else v
  have use (v) : f v = v ∨ Subsingleton (DomainAt T.domains v) := by
    by_cases h : Subsingleton (DomainAt T.domains v)
    · exact .inr h
    · exact .inl (ite_eq_right h)
  have incl : domainShapes (onVars f T).domains ⊆ shapes := by
    intro D hD
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hD
    have e : rawDomain (onVars f T).domains v = rawDomain T.domains (f v) := by
      ext a; exact mem_rawDomain.trans (mem_variableDomains.trans mem_rawDomain.symm)
    change rawDomain (onVars f T).domains v ∈ shapes
    rw [e]
    by_cases h : Subsingleton (DomainAt T.domains v)
    · simpa only [f,ite_eq_left h] using keep u nu
    · simpa only [f,ite_eq_right h] using keep v h
  let F := singletonSurjections (T := T) f use (fun v => by
    obtain ⟨a,ha⟩ := red.inhabited v; exact ⟨⟨a,red.subset ha⟩⟩)
  exact F.ranked_hit nl (fun k => onVars_pcStage f (elig k)) cl sd red (onVars_induced f uniform)
    (safe _ ((shapeRank_mono incl).trans_lt small))

end ZhukCSP.StrategyStage
