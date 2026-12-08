import ZhukCSP.InducedDomains
import ZhukCSP.MinimalStrategies
import ZhukCSP.PCClassIntersection
import ZhukCSP.CoverProjection

namespace ZhukCSP

variable [Fintype A] [DecidableEq V] [DecidableEq A] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m}

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem restrictDomains_subset (D : Domains V A) (P : V → Set A) : restrictDomains D P ⊆ D := by
  classical exact Finset.filter_subset ..

/-- The target PC reduction traces to a one-consistent PC reduction on a
value component. Each of its quotient coordinates is either constant on
the component or maps the component onto its original PC factor. -/
theorem component_pc_strategy (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (sd : SolutionsSubdirect net D)
    (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E)
    (u : V) (c : A) (hc : (u,c) ∈ E) (walk : ∀ x y, Nonempty (Walk net x y)) :
    let F := restrictDomains D (componentPart net D (u,c))
    let G := restrictDomains E (componentPart net D (u,c))
    ∃ op : ∀ v, Op (DomainAt F v) m, (∀ v, SpecialWNU (op v)) ∧ (∀ r, (net r).CompatibleOn F op) ∧
      SolutionsSubdirect net F ∧ StrategyReduction net F (fun v => PCSubuniverse (op v)) G ∧
      (∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D F v)) ∧
      ∀ v, AlgHom (singleAlg (op v)) (singleAlg (w v)) (domainIncl (restrictDomains_subset D _) v) := by
  classical
  let part := componentPart net D (u,c)
  let F := restrictDomains D part
  let G := restrictDomains E part
  have le : F ⊆ D := Finset.filter_subset ..
  have cc := subdirect_cycle_consistent sd
  have closed (v) := component_fiber_closed cl cc hw u ⟨c,seed.subset hc⟩ v (walk u v)
  let op := inducedOp le closed
  have inc (v) := domainIncl_hom le closed v
  have inh (v) : ∃ a, (v,a) ∈ G :=
    component_meets_reduction seed.subset seed.one hc (walk u v).some
  have sub : G ⊆ F := fun _ h => Finset.mem_filter.mpr
    ⟨seed.subset (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  refine ⟨op,fun v => special_wnu_of_injective (inc v) (domainIncl_injective le v) (hw v),
    fun r => (net r).compatible_induced (cl r) le closed,component_subdirect sd walk _,
    ⟨sub,component_intersection_one seed.subset seed.one _,inh,fun v => ?_⟩,closed,inc⟩
  obtain ⟨a,ha⟩ := inh v
  let z : DomainAt D v := ⟨a,le (sub ha)⟩
  have repr (b : DomainAt D v) : (∃ y : DomainAt F v, domainIncl le v y = b) ↔
      (valueCongruence cl cc v).r b z := by
    rw [← component_as_class cl cc z (show z.val ∈ part v from (Finset.mem_filter.mp ha).2) b]
    constructor
    · rintro ⟨y,rfl⟩; exact (Finset.mem_filter.mp y.property).2
    · intro h; exact ⟨⟨b.val,Finset.mem_filter.mpr ⟨b.property,h⟩⟩,Subtype.ext rfl⟩
  have eqn : domainFiber F G v = domainIncl le v ⁻¹' domainFiber D E v := by
    ext b; exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr
      ⟨h,(Finset.mem_filter.mp b.property).2⟩⟩
  rw [eqn]
  exact pc_trace_on_class (hw v) (cf v) (inc v) _ z repr (seed.typed v)
    ⟨⟨a,sub ha⟩,(Finset.mem_filter.mp ha).1⟩

/-- Nonlinked descent in 9.4 for networks on their occurring variables.
The first component is proper and subdirect. If its fibers have no proper
binary absorbers or centers, the final minimal PC step already follows. -/
theorem nonlinked_pc_component [Fintype V] [Fintype J] (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (irr : Irreducible net D)
    (nf : ¬ Fragmented net) (nl : ¬ InstanceLinked net D) (active : ∀ v, Occurs net v)
    (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E) :
    ∃ (F : Domains V A) (strict : F ⊂ D) (op : ∀ v, Op (DomainAt F v) m) (G : Domains V A), G ⊆ E ∧
      (∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D F v)) ∧
      (∀ v, AlgHom (singleAlg (op v)) (singleAlg (w v)) (domainIncl strict.subset v)) ∧
      SolutionsSubdirect net F ∧ (∀ v, SpecialWNU (op v)) ∧ (∀ r, (net r).CompatibleOn F op) ∧
      StrategyReduction net F (fun v => PCSubuniverse (op v)) G ∧
      ((∀ v, CenterFree (op v)) → (∀ v, BinaryFree (singleAlg (op v))) →
        ∃ T ⊆ G, StrategyReduction net F (fun v => PCSubuniverse (op v)) T ∧ ∀ v, Minimal
          (fun B : Set (DomainAt F v) => B.Nonempty ∧ PCSubuniverse (op v) B) (domainFiber F T v)) := by
  classical
  have sd := ((irr V J net D (projected_refl net D)).resolve_left nf).resolve_left nl
  unfold InstanceLinked at nl
  push Not at nl
  obtain ⟨u,_,a,b,ha,hb,apart⟩ := nl
  obtain ⟨c,hc⟩ := seed.inhabited u
  obtain ⟨op,special,comp,sdf,red,closed,inc⟩ := component_pc_strategy cl hw cf sd seed u c hc
    (fun x y => walk_of_not_fragmented nf (active x) (active y))
  have lt := component_card_lt (net := net) (c := c) ha hb apart
  exact ⟨_,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun e => (ne_of_lt lt) (congrArg Finset.card e)⟩,
    op,_,Finset.filter_subset ..,closed,inc,sdf,special,comp,red,
    fun fc fb => minimal_pc_strategy (subdirect_cycle_consistent sdf) comp special fc fb red⟩

end ZhukCSP
