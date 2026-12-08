import ZhukCSP.IncidenceComponents
import ZhukCSP.T3UniformComponent
import ZhukCSP.MinimalNonlinearProjection

namespace ZhukCSP

/-- At a marked variable of a uniform component, every outside incidence
strictly contains the component incidence. A minimal incidence below it
must be adjacent to the marked one and consequently belongs to the component. -/
theorem uniform_outside_strict [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w) (root : J)
    {γ : ∀ v, Congruence (singleAlg (w v))}
    (same : ∀ (r : incidenceComponent H root) (i : Fin (net r.val).arity),
      H.con r.val ((net r.val).scope i) = γ ((net r.val).scope i))
    (adj : ∀ v, Occurs (fun r : incidenceComponent H root => net r.val) v →
      ∀ r k, MinimalIncidence H r v → MinimalIncidence H k v → AdjacentCongruences (H.con r v) (H.con k v))
    (v : H.minVars (incidenceComponent H root)) (r : J) (out : r ∉ incidenceComponent H root)
    (occ : (net r).mentions v.val) : StrictCongruenceAbove (γ v.val).r (H.con r v.val) := by
  classical
  obtain ⟨k,hk,ok,minimum⟩ := v.property
  have mk : MinimalIncidence H k v.val := ⟨ok,minimum⟩
  have active : Occurs (fun r : incidenceComponent H root => net r.val) v.val :=
    ⟨⟨k,hk⟩,ok⟩
  have atV (s : J) (hs : s ∈ incidenceComponent H root) (os : (net s).mentions v.val) :
      H.con s v.val = γ v.val := by
    obtain ⟨j,ej⟩ := os
    exact ej ▸ same ⟨s,hs⟩ j
  have inside (s : J) (ms : MinimalIncidence H s v.val) : s ∈ incidenceComponent H root :=
    incidenceComponent_closed H hk ⟨v.val,ok,ms.1,adj v.val active k s mk ms⟩
  obtain ⟨l,ml,below⟩ := minimal_incidence_below H occ
  have le : ConLe (γ v.val) (H.con r v.val) := atV l (inside l ml) ml.1 ▸ below
  refine ⟨le,?_⟩
  by_contra! back
  apply out (inside r ⟨occ,fun s os sub => ?_⟩)
  have kr := atV k hk ok
  have sk : ConLe (H.con s v.val) (H.con k v.val) := fun a b h => kr.symm ▸ back a b (sub _ _ h)
  exact fun a b h => minimum s os sk _ _ (kr.symm ▸ back a b h)

/-- Case 1 of 9.13 on an actual adjacency component for each of the
three minimal nonlinear reduction types. The original component is
subdirect and has one reduced solution. All local outside inequalities,
the reduced subdirectness and the path transports follow. -/
theorem zhuk_9_13_uniform_nonlinear [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (root : J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (inj : ∀ r ∈ incidenceComponent H root, Function.Injective (net r).scope)
    (sd : SolutionsSubdirect (fun r : incidenceComponent H root => net r.val) D)
    (uniform : ∀ (r : incidenceComponent H root) (i : Fin (net r.val).arity),
      H.con r.val ((net r.val).scope i) =
        valueCongruence (fun k : incidenceComponent H root => cl k.val) (subdirect_cycle_consistent sd) ((net r.val).scope i))
    (adj : ∀ v, Occurs (fun r : incidenceComponent H root => net r.val) v →
      ∀ r k, MinimalIncidence H r v → MinimalIncidence H k v → AdjacentCongruences (H.con r v) (H.con k v))
    {z : V} (active : Occurs (fun r : incidenceComponent H root => net r.val) z)
    (le : E ⊆ D) (minimal : MinimalNonlinearReduction w E) (cr : CrucialIn net D E w)
    (sat : ∃ s, NetworkSolution (fun r : incidenceComponent H root => net r.val) E s) :
    ¬ ∃ s, NetworkSolution (T3Network H (incidenceComponent H root) irr)
      (copyDomains (H.minVars (incidenceComponent H root)) E) s :=
  t3_absence_uniform_component H _ irr cl inj (subdirect_cycle_consistent sd) (incidenceComponent_not_fragmented H root)
    uniform (uniform_outside_strict H root uniform adj) active le cr
    (minimal_nonlinear_solutions_subdirect (fun r => cl r.val) hw sd le minimal sat)

end ZhukCSP
