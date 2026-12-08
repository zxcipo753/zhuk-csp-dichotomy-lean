import ZhukCSP.ComponentStrategies
import ZhukCSP.PCStrategyTraces
import ZhukCSP.MinimalStrongDescent

namespace ZhukCSP

variable {J : Type} [Fintype J] [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D target : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

/-- Each binary or central step strictly reduces the sum of the finite
domain sizes. At the first eligible stage the tree invariant supplies the
terminal minimal PC reduction. -/
theorem strategy_to_pc_trace {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (trace : PCTrace net D w target) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (sd : SolutionsSubdirect net D) (inh : ∀ v, ∃ a, (v,a) ∈ D) :
    MinimalNonlinearStrategyTo net target D w := by
  classical
  by_cases inside : D ⊆ target
  · exact .done inside
  by_cases eligible : PCStage w
  · obtain ⟨F,le,red,minimal⟩ := trace.finish (subdirect_cycle_consistent sd) cl hw eligible.2 eligible.1
    exact .pc (Finset.ssubset_iff_subset_ne.mpr ⟨red.subset,fun e => inside (e ▸ le)⟩) eligible red minimal le
  obtain ⟨F,lt,step,dir,live⟩ := choose_minimal_strong cl hw sd inh eligible
  have oc := (subdirect_cycle_consistent dir).1
  let closed := fun v => (step.strong.at_domain v).closed
  have next := trace.descend (subdirect_cycle_consistent sd).1 cl hw lt.subset oc live step.strong
  refine .strong lt step oc live (strategy_to_pc_trace next
    (fun r => (net r).compatible_induced (cl r) lt.subset closed) (fun v => ?_) dir live)
  exact special_wnu_of_injective (domainIncl_hom lt.subset closed v) (domainIncl_injective lt.subset v) (hw v)
termination_by D.card
decreasing_by exact Finset.card_lt_card lt

/-- Zhuk 9.4 on a network whose variables occur in its constraints. The
first proper subdirect reduction carries the induced domain algebras. A
finite minimal nonlinear strategy on it ends inside the prescribed PC box. -/
theorem nonlinked_pc_minimal_strategy (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (irr : Irreducible net D)
    (nf : ¬ Fragmented net) (nl : ¬ InstanceLinked net D) (active : ∀ v, Occurs net v)
    (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) target) :
    ∃ (F : Domains V A) (strict : F ⊂ D) (op : ∀ v, Op (DomainAt F v) m),
      (∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D F v)) ∧
      (∀ v, AlgHom (singleAlg (op v)) (singleAlg (w v)) (domainIncl strict.subset v)) ∧
      SolutionsSubdirect net F ∧ MinimalNonlinearStrategyTo net target F op := by
  obtain ⟨F,lt,op,G,le,closed,inc,sd,special,comp,red,_⟩ :=
    nonlinked_pc_component cl hw cf irr nf nl active seed
  have live (v) : ∃ a, (v,a) ∈ F := by obtain ⟨a,ha⟩ := red.inhabited v; exact ⟨a,red.subset ha⟩
  exact ⟨F,lt,op,closed,inc,sd,(strategy_to_pc_trace (PCTrace.of_reduction red) comp special sd live).mono le⟩

end ZhukCSP
