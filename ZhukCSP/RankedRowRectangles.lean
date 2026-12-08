import ZhukCSP.RankedLocalSafety

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A]

/-- An all-cut parallelogram law lifts from the essential projection back
to its full cylinder. Only the induced partition of essential columns matters. -/
theorem rectangle_of_essential {q : Table V A} {D : Domains V A} (inj : Function.Injective q.scope)
    (rect : ∀ L, cornerExtension L ((q.essentialTable D).typedRows D) = (q.essentialTable D).typedRows D)
    (L : Set (Fin q.arity)) : cornerExtension L (q.typedRows D) = q.typedRows D := by
  classical
  apply Set.Subset.antisymm _ (cornerExtension_contains ..)
  rintro x ⟨y,h₁,h₂,h₃⟩
  let c := fun i => (q.essentialEnumeration D i).val
  have comm (a b : q.Local D) : q.essentialView D (spliceTuple L a b) =
      spliceTuple (c ⁻¹' L) (q.essentialView D a) (q.essentialView D b) := by
    funext i
    rfl
  apply (q.essential_rows D inj x).mp
  rw [← rect (c ⁻¹' L)]
  exact ⟨q.essentialView D y,comm x y ▸ (q.essential_rows D inj _).mpr h₁,
    (q.essential_rows D inj _).mpr h₂,comm y x ▸ (q.essential_rows D inj _).mpr h₃⟩

variable [Fintype V] {S : StrategyStage V A m} {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- The one-consistent branch of the rectangularity argument in 41(1a).
The all-weaker witness forces the selected row to survive crucialization.
The only recursive call is on an essential-scope weakening at lower mass. -/
theorem ranked_retained_rectangle (inj : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (rows : ∀ r, ∃ t, (net r).Valid S.domains t)
    (C : ∀ v, Subalg (domainAlg S.special v)) (base : ∀ v, Strong (C v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (C v).elts)))
    (bad : ¬ ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (C v).elts)
    (r : J) (weak : ∃ x : DomainAssignment S.domains, (∀ v, x v ∈ (C v).elts) ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover S.op).Satisfied x.values)
    {d} (lt : reductionMass (boxDomains S.domains (fun v => (C v).elts)) < d)
    (below : CrucialStructureBelow S d) : ∀ L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains := by
  classical
  let box := {x : DomainAssignment S.domains | ∀ v, x v ∈ (C v).elts}
  obtain ⟨x,bc,other,hw⟩ := weak
  obtain ⟨F,fc⟩ := select_scoped_crucial inj cl (box := box) ⟨x,bc⟩ (fun ⟨y,by',sy⟩ => bad ⟨y,sy,by'⟩)
  let _ := F.finite
  let N k := (F.table k).essentialTable S.domains
  let G := F.cover.comp (essential_network_cover F.table S.domains)
  have di (k) : Function.Injective (F.table k).scope := inj (F.origin k)
  have live (v) : ∃ a, (v,a) ∈ S.domains := ⟨_,(x v).property⟩
  obtain ⟨k,e,eqn⟩ := F.retains fc.1 r ⟨x,bc,other,hw⟩
  have inv := (below N C lt (fun j => (F.table j).essential_scope_injective _ (di j))
    (fun j => (F.table j).essential_columns _ (di j)) (fun j => (F.table j).essential_closed (di j) live (F.compatible j))
    (G.cycleConsistent cc) (G.irreducible cc irr live rows) base
    (cover_one_on_same_variables G rfl (Finset.filter_subset ..) one) (crucial_essential_rows di live fc)).1 k
  subst r
  have same : (F.table k).typedRows S.domains = (net (F.origin k)).typedRows S.domains :=
    (Set.ext (fun z => (net _).mem_onScope _ z)).trans eqn
  exact fun L => same ▸ rectangle_of_essential (di k) inv L

end ZhukCSP.Simplified
