import ZhukCSP.Coverings

namespace ZhukCSP

theorem subdirect_cycle_consistent {net : J → Table V A} {D : Domains V A}
    (sd : SolutionsSubdirect net D) : CycleConsistent net D := by
  constructor
  · rintro ⟨v,a⟩ ha
    obtain ⟨s,hs,he⟩ := sd _ _ ha; exact he ▸ solution_supported hs v
  · intro v a ha p; obtain ⟨s,hs,he⟩ := sd _ _ ha; exact he ▸ p.solution_connects hs

theorem subdirect_irreducible {net : J → Table V A} {D : Domains V A}
    (sd : SolutionsSubdirect net D) : Irreducible net D := by
  rintro W L _ _ child E ⟨f,dom,rows⟩
  right; right; intro v a ha
  obtain ⟨s,hs,he⟩ := sd _ _ ((dom _ _).mp ha)
  refine ⟨s ∘ f,⟨fun v => (dom _ _).mpr (hs.1 _),?_⟩,he⟩
  intro l; obtain ⟨r,cols,scope,eqn⟩ := rows l
  have h := (eqn ((s ∘ f) ∘ (child l).scope)).mpr
    ⟨s ∘ (net r).scope,⟨hs.2 r,fun _ => hs.1 _,fun _ _ h => congrArg s h⟩,funext (fun i => congrArg s (scope i))⟩
  exact h.1

def componentPart (net : J → Table V A) (D : Domains V A) (root : V × A) (v : V) :
    Set A := {b | ConnectedValues net D root (v,b)}

theorem row_in_component {net : J → Table V A} {D : Domains V A} {root : V × A}
    {r : J} {t : Tuple A (net r).arity} (ht : (net r).Valid D t) {i}
    (hi : t i ∈ componentPart net D root ((net r).scope i)) (j : Fin (net r).arity) :
    t j ∈ componentPart net D root ((net r).scope j) := by
  obtain ⟨p,hp⟩ := hi
  exact ⟨p.step r i j,t,ht,hp,rfl⟩

/-- Intersecting a 1-consistent reduction with a component of the old
instance preserves 1-consistency. Supporting rows stay entirely inside the
component as soon as one of their coordinates belongs to it. -/
theorem component_intersection_one {net : J → Table V A} {D E : Domains V A} (le : E ⊆ D)
    (one : OneConsistent net E) (root : V × A) :
    OneConsistent net (restrictDomains E (componentPart net D root)) := by
  classical
  rintro ⟨v,a⟩ ha r i eqn
  have h := Finset.mem_filter.mp ha
  obtain ⟨t,ht,hi⟩ := one _ h.1 r i eqn
  have old : (net r).Valid D t := ⟨ht.1,fun j => le (ht.2.1 j),ht.2.2⟩
  have member : t i ∈ componentPart net D root ((net r).scope i) := by simpa [eqn,hi] using h.2
  exact ⟨t,⟨ht.1,fun j => Finset.mem_filter.mpr ⟨ht.2.1 j,row_in_component old member j⟩,ht.2.2⟩,hi⟩

/-- On a connected variable graph, every solution through a component point
stays entirely in that component. -/
theorem component_subdirect {net : J → Table V A} {D : Domains V A} (sd : SolutionsSubdirect net D)
    (graph : ∀ v u, Nonempty (Walk net v u)) (root : V × A) :
    SolutionsSubdirect net (restrictDomains D (componentPart net D root)) := by
  classical
  intro v a ha; obtain ⟨hd,hc⟩ := Finset.mem_filter.mp ha
  obtain ⟨s,hs,he⟩ := sd v a hd
  refine ⟨s,(restrict_solution_iff _ _).mpr ⟨hs,fun u => ?_⟩,he⟩
  obtain ⟨p⟩ := graph v u
  exact connectedValues_trans hc ⟨p,he ▸ p.solution_connects hs⟩

theorem Walk.supports_forward {net : J → Table V A} {E : Domains V A} (one : OneConsistent net E)
    {u v} (p : Walk net u v) {a} (ha : (u,a) ∈ E) : ∃ b, p.Connects E a b := by
  induction p with
  | nil => exact ⟨a,rfl,ha⟩
  | step r i j p ih =>
    obtain ⟨b,hb⟩ := ih; obtain ⟨t,ht,he⟩ := one _ (Walk.end_mem hb) r i rfl
    exact ⟨t j,t,ht,he.symm ▸ hb,rfl⟩

theorem Walk.connects_mono {net : J → Table V A} {E D : Domains V A} (le : E ⊆ D)
    {u v a b} (p : Walk net u v) (h : p.Connects E a b) : p.Connects D a b := by
  induction p generalizing b with
  | nil => exact ⟨h.1,le h.2⟩
  | step r i j p ih =>
    obtain ⟨t,ht,hc,he⟩ := h
    exact ⟨t,⟨ht.1,fun k => le (ht.2.1 k),ht.2.2⟩,ih hc,he⟩

/-- A component through a reduced root value meets the reduced domain at
every reachable variable. Together with the preceding two results this is the
semantic descent in the nonlinked branch of 9.7. -/
theorem component_meets_reduction {net : J → Table V A} {D E : Domains V A} (le : E ⊆ D)
    (one : OneConsistent net E) {u a} (ha : (u,a) ∈ E) {v} (p : Walk net u v) :
    ∃ b, (v,b) ∈ restrictDomains E (componentPart net D (u,a)) := by
  classical
  obtain ⟨b,hb⟩ := p.supports_forward one ha
  exact ⟨b,Finset.mem_filter.mpr ⟨Walk.end_mem hb,⟨p,p.connects_mono le hb⟩⟩⟩

/-- Strict decrease on the fixed variable set: at least one of any two
unlinked root values is excluded from the chosen component. -/
theorem component_card_lt {net : J → Table V A} {D : Domains V A} {u : V} {a b c : A}
    (ha : (u,a) ∈ D) (hb : (u,b) ∈ D) (apart : ¬ ConnectedValues net D (u,a) (u,b)) :
    (restrictDomains D (componentPart net D (u,c))).card < D.card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun eqn => apart ?_⟩
  obtain ⟨p,hp⟩ := (Finset.mem_filter.mp (eqn.symm ▸ ha)).2
  have hq : ConnectedValues net D (u,c) (u,b) := (Finset.mem_filter.mp (eqn.symm ▸ hb)).2
  exact connectedValues_trans ⟨p.reverse,p.connects_reverse hp⟩ hq

end ZhukCSP
