import ZhukCSP.StrategyBoxes

namespace ZhukCSP

/-- A one-consistent reduction with the specified algebraic type at every
variable. Fibers and minimality are relative to the original domain. -/
structure StrategyReduction (net : J → Table V A) (D : Domains V A)
    (P : ∀ v, Set (DomainAt D v) → Prop) (E : Domains V A) : Prop where
  subset : E ⊆ D
  one : OneConsistent net E
  inhabited : ∀ v, ∃ a, (v,a) ∈ E
  typed : ∀ v, P v (domainFiber D E v)

theorem StrategyReduction.full {net : J → Table V A} {D : Domains V A}
    {P : ∀ v, Set (DomainAt D v) → Prop} (one : OneConsistent net D)
    (inh : ∀ v, ∃ a, (v,a) ∈ D) (full : ∀ v, P v Set.univ) : StrategyReduction net D P D := by
  refine ⟨fun _ h => h,one,inh,fun v => ?_⟩
  have e : domainFiber D D v = Set.univ := Set.eq_univ_iff_forall.mpr fun a => a.property
  rw [e]; exact full v

theorem StrategyReduction.fiber_nonempty {net : J → Table V A} {D E : Domains V A}
    {P : ∀ v, Set (DomainAt D v) → Prop} (h : StrategyReduction net D P E) (v : V) :
    (domainFiber D E v).Nonempty := by
  obtain ⟨a,ha⟩ := h.inhabited v; exact ⟨⟨a,h.subset ha⟩,ha⟩

/-- The tree at each root computes its full surviving domain. Transfer an
algebraic projection theorem on trees to the greatest one-consistent box. -/
theorem enforce_box_reduction {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D : Domains V A} {P : ∀ v, Set (DomainAt D v) → Prop}
    (C : ∀ v, Set (DomainAt D v))
    (proj : ∀ v (t : SupportTree net v), let U := SupportTree.coord t.root t.label_root '' t.box C
      U.Nonempty ∧ P v U) : StrategyReduction net D P (enforce net (boxDomains D C)) := by
  classical
  have spec := enforce_spec net (boxDomains D C)
  have h (v) : (domainFiber D (enforce net (boxDomains D C)) v).Nonempty ∧
      P v (domainFiber D (enforce net (boxDomains D C)) v) := by
    obtain ⟨t,ht⟩ := enforce_tree_domains net (boxDomains D C) v
    have e : domainFiber D (enforce net (boxDomains D C)) v =
        {a : DomainAt D v | t.Holds (boxDomains D C) a.val} := Set.ext (fun a => ht a.val)
    rw [e,t.box_root_image]
    exact proj v t
  exact ⟨spec.1.trans (Finset.filter_subset ..),spec.2.1,
    fun v => by obtain ⟨a,ha⟩ := (h v).1; exact ⟨a.val,ha⟩,fun v => (h v).2⟩

theorem enforce_refineAt_subset {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    (net : J → Table V A) {D E : Domains V A} {u} {B : Set (DomainAt D u)}
    (sub : B ⊆ domainFiber D E u) :
    let F := enforce net (boxDomains D (refineAt D E u B))
    F ⊆ E ∧ domainFiber D F u ⊆ B := by
  classical
  have h := (enforce_spec net (boxDomains D (refineAt D E u B))).1
  constructor
  · rintro ⟨v,a⟩ ha
    obtain ⟨b,hb,eqn⟩ := (Finset.mem_filter.mp (h ha)).2
    change b.val = a at eqn
    exact eqn ▸ hb.1
  · intro a ha
    have hg := (mem_boxDomains a).mp (h ha)
    rwa [refineAt_same sub] at hg

/-- The minimization step in 9.3. The refinement hypothesis asks to extend
one smaller block on an arbitrary one-consistent reduction. The conclusion
is inclusion-minimality at each variable separately. -/
theorem minimal_strategy_of_refinements [Finite V] [Finite A] {net : J → Table V A} {D E : Domains V A}
    {P : ∀ v, Set (DomainAt D v) → Prop} (seed : StrategyReduction net D P E)
    (extend : ∀ F, StrategyReduction net D P F → ∀ u (B : Set (DomainAt D u)),
      B.Nonempty → P u B → B ⊆ domainFiber D F u →
        ∃ G ⊆ F, StrategyReduction net D P G ∧ domainFiber D G u ⊆ B) :
    ∃ F ⊆ E, StrategyReduction net D P F ∧ ∀ u, Minimal
      (fun B : Set (DomainAt D u) => B.Nonempty ∧ P u B) (domainFiber D F u) := by
  obtain ⟨F,below,hF⟩ := Finite.exists_le_maximal (α := (Domains V A)ᵒᵈ)
    (p := fun F => StrategyReduction net D P F) seed
  refine ⟨F,below,hF.1,fun u => ⟨⟨hF.1.fiber_nonempty u,hF.1.typed u⟩,?_⟩⟩
  rintro B ⟨ne,hB⟩ sub
  obtain ⟨G,le,g,atU⟩ := extend F hF.1 u B ne hB sub
  exact fun a ha => atU (hF.2 g le ha)

end ZhukCSP
