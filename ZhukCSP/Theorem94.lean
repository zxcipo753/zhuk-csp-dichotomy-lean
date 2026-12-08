import ZhukCSP.NonlinearStrategy
import ZhukCSP.ActiveComponents

namespace ZhukCSP

/-- Zhuk 9.4. In a nonlinked, unfragmented irreducible finite instance,
a prescribed one-consistent PC reduction contains the end of a finite
minimal nonlinear strategy on a proper subdirect reduction. Variables that
occur in no constraint keep their full domains at the component step. -/
theorem zhuk_9_4 {J V A : Type} [Fintype J] [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (irr : Irreducible net D)
    (nf : ¬ Fragmented net) (nl : ¬ InstanceLinked net D)
    (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E) :
    ∃ (F : Domains V A) (lt : F ⊂ D) (op : ∀ v, Op (DomainAt F v) m),
      (∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D F v)) ∧
      (∀ v, AlgHom (singleAlg (op v)) (singleAlg (w v)) (domainIncl lt.subset v)) ∧
      SolutionsSubdirect net F ∧ MinimalNonlinearStrategyTo net E F op := by
  classical
  have dir := ((irr V J net D (projected_refl net D)).resolve_left nf).resolve_left nl
  have cc := subdirect_cycle_consistent dir
  unfold InstanceLinked at nl; push Not at nl
  obtain ⟨u,ou,a,b,ha,hb,apart⟩ := nl
  obtain ⟨c,hc⟩ := seed.inhabited u
  let part := activePart net D (u,c)
  let F := restrictDomains D part
  let G := restrictDomains E part
  have lt : F ⊂ D := active_component_proper ou ha hb apart c
  have sub : G ⊆ F := fun _ h => Finset.mem_filter.mpr
    ⟨seed.subset (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have live (v) : ∃ a, (v,a) ∈ G := active_component_live seed.subset seed.one seed.inhabited nf ou hc v
  have classes (v) : ∃ (σ : Congruence (singleAlg (w v))) (z : DomainAt D v),
      ∀ y : DomainAt D v, (v,y.val) ∈ F ↔ σ.r y z := by
    obtain ⟨d,hd⟩ := live v
    let z : DomainAt D v := ⟨d,lt.subset (sub hd)⟩
    by_cases active : Occurs net v
    · have inside : d ∈ part v := (Finset.mem_filter.mp hd).2
      refine ⟨valueCongruence cl cc v,z,fun y => ?_⟩
      have eqn := component_as_class cl cc z (inside active) y
      exact ⟨fun h => eqn.mp ((show y.val ∈ part v from (Finset.mem_filter.mp h).2) active),
        fun h => Finset.mem_filter.mpr ⟨y.property,fun _ => eqn.mpr h⟩⟩
    · let top : Congruence (singleAlg (w v)) := { toSetoid := ⊤,compat := fun _ _ _ _ => trivial }
      exact ⟨top,z,fun y => ⟨fun _ => trivial,fun _ => Finset.mem_filter.mpr
        ⟨y.property,fun h => (active h).elim⟩⟩⟩
  choose σ z hz using classes
  have closed (v) : IsSubuniverse (singleAlg (w v)) (domainFiber D F v) := by
    intro s x hx; apply (hz v _).mpr
    have key := (σ v).compat () x (fun _ => z v) (fun k => (hz v _).mp (hx k))
    change (σ v).r (w v x) (w v (fun _ => z v)) at key
    rwa [(hw v).1.2.1] at key
  let op := inducedOp lt.subset closed
  have inc (v) := domainIncl_hom lt.subset closed v
  have sd : SolutionsSubdirect net F := active_component_subdirect dir nf ou (seed.subset hc)
  have pc (v) : PCSubuniverse (op v) (domainFiber F G v) := by
    have range (y : DomainAt D v) : (∃ x, domainIncl lt.subset v x = y) ↔ (σ v).r y (z v) :=
      (Iff.intro (fun ⟨x,e⟩ => (congrArg (fun p : DomainAt D v => (v,p.val) ∈ F) e).mp x.property)
        (fun h => ⟨⟨y.val,h⟩,Subtype.ext rfl⟩)).trans (hz v y)
    have eqn : domainFiber F G v = domainIncl lt.subset v ⁻¹' domainFiber D E v := Set.ext (fun x =>
      ⟨fun h => (Finset.mem_filter.mp h).1,fun h => Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp x.property).2⟩⟩)
    obtain ⟨d,hd⟩ := live v
    rw [eqn]
    exact pc_trace_on_class (hw v) (cf v) (inc v) _ _ range (seed.typed v)
      ⟨⟨d,sub hd⟩,(Finset.mem_filter.mp hd).1⟩
  have red : StrategyReduction net F (fun v => PCSubuniverse (op v)) G :=
    ⟨sub,active_component_one seed.subset seed.one,live,pc⟩
  refine ⟨F,lt,op,closed,inc,sd,(strategy_to_pc_trace (PCTrace.of_reduction red)
    (fun r => (net r).compatible_induced (cl r) lt.subset closed)
    (fun v => special_wnu_of_injective (inc v) (domainIncl_injective lt.subset v) (hw v)) sd
    (fun v => by obtain ⟨d,hd⟩ := live v; exact ⟨d,sub hd⟩)).mono (restrictDomains_subset E part)⟩

end ZhukCSP
