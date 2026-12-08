import ZhukCSP.ProjectedPathDescent

namespace ZhukCSP.StrategyStage

variable {J V A : Type} [Fintype A] {net : J → Table V A} {S : StrategyStage V A m} {E : Domains V A}

/-- Minimality restores support at every column from one coherent reduced
row at each table. The row witnesses can be chosen independently. -/
theorem MinimalDomainStep.one_of_rows (red : MinimalDomainStep S E)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (one : OneConsistent net S.domains)
    (rows : ∀ r, ∃ t, (net r).Valid E t) : OneConsistent net E := by
  classical
  rintro ⟨v,a⟩ ha r i hi
  let T := net r
  let F := OccurrenceFormula.atom T (cl r)
  let R := {x : (j : Fin T.arity) → DomainAt S.domains (T.scope j) | (fun j => (x j).val) ∈ F.rows}
  have sd : CoordinateSubdirect R := by
    intro j b
    obtain ⟨t,h,e⟩ := one _ b.property r j rfl
    exact ⟨fromTuple t h.2.1,⟨h.1,h.2.2⟩,Subtype.ext e⟩
  obtain ⟨row,hr⟩ := rows r
  let z (j : Fin T.arity) : DomainAt S.domains (T.scope j) := ⟨row j,red.subset (hr.2.1 j)⟩
  have hz : z ∈ R := ⟨hr.1,hr.2.2⟩
  have atI : (T.scope i,a) ∈ E := (congrArg (fun v => (v,a) ∈ E) hi).mpr ha
  obtain ⟨x,hx,fit,e⟩ := zhuk_8_5_relation (R := R) (C := fun j => domainFiber S.domains E (T.scope j))
    (fun j => S.special (T.scope j)) F.closed sd (fun e j => red.binaryFree e _)
    (fun e j => red.centerFree e _) (fun j => red.minimal _) ⟨z,hz,hr.2.1⟩ i ⟨a,red.subset atI⟩ atI
  exact ⟨_,⟨hx.1,fit,hx.2⟩,congrArg Subtype.val e⟩

theorem MinimalDomainStep.oneConsistent (red : MinimalDomainStep S E)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (one : OneConsistent net S.domains)
    {s} (sol : NetworkSolution net E s) : OneConsistent net E :=
  red.one_of_rows cl one (fun r => ⟨s ∘ (net r).scope,sol.2 r,fun _ => sol.1 _,fun _ _ e => congrArg s e⟩)

theorem MinimalDomainStep.cycleConsistent (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    {s} (sol : NetworkSolution net E s) : CycleConsistent net E :=
  (NetworkFormulas.direct cl).reduced_cycles red nk (NetworkFormulas.direct_model cl S.domains)
    (NetworkFormulas.direct_model cl E) cc (red.oneConsistent cl cc.1 sol) sol

/-- In the definition of irreducibility every projected row can use its
own private parent columns. A linked parent supplies a full walk, and a
subdirect parent supplies a full unary solution projection. -/
theorem MinimalDomainStep.irreducible [Fintype V] (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) {s} (sol : NetworkSolution net E s) : Irreducible net E := by
  classical
  intro W L _ _ child F projected
  obtain ⟨f,dom,row⟩ := projected
  choose r cols scope valid using row
  let P : ProjectedColumns net child := ⟨f,r,cols,scope⟩
  have M : (P.formulas cl).Model E F := ⟨dom,fun k t => (valid k t).trans (P.rows_iff cl)⟩
  have childSat : NetworkSolution child F (s ∘ f) := by
    refine ⟨fun v => (dom _ _).mpr (sol.1 _),fun k => ((valid k _).mpr ?_).1⟩
    exact ⟨s ∘ (net (r k)).scope,⟨sol.2 _,fun _ => sol.1 _,fun _ _ e => congrArg s e⟩,
      funext (fun i => congrArg s (scope k i))⟩
  have proj := P.is_projected S.domains
  rcases irr _ _ _ _ proj with frag | linked | subdirect
  · exact .inl frag
  · obtain ⟨G⟩ := projected_is_cover proj
    exact .inr (.inl (P.reduced_linked cl M red nk (G.cycleConsistent cc) linked childSat))
  · apply Or.inr; apply Or.inr; apply (P.formulas cl).allRows_subdirect red nk M _ childSat
    intro v a ha
    obtain ⟨t,h,e⟩ := subdirect v a (P.domain_iff.mpr ha)
    have rows (k) := (P.valid_tables S.domains k _).mp
      (show (P.tables S.domains k).Valid (P.domains S.domains) (t ∘ (child k).scope) from
        ⟨h.2 k,fun _ => h.1 _,fun _ _ eqn => congrArg t eqn⟩)
    obtain ⟨x,hx,ex⟩ := P.solution_rows rows (fun w => P.domain_iff.mp (h.1 w)) cl
    exact ⟨x,hx,(ex v).trans e⟩

/-- Lemma 8.6 for the minimal binary absorbing, central and linear
reductions. The original network has no global subdirectness hypothesis. -/
theorem zhuk_8_6_nonpc [Fintype V] (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) {s} (sol : NetworkSolution net E s) :
    CycleConsistent net E ∧ Irreducible net E :=
  ⟨red.cycleConsistent nk cl cc sol,red.irreducible nk cl cc irr sol⟩

end ZhukCSP.StrategyStage
