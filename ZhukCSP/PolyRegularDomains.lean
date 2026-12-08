import ZhukCSP.PolyCrucialConnectivity
import ZhukCSP.PolyLinkedChecks

namespace ZhukCSP.PolyWeakening

open Search PolyLaws PolySolve PolyProjection PolyIrreducibility
variable {w : Op (Fin d) (m+2)} {D : State n d}

def regularDomains (sub : Subsolver n d) (w : Op (Fin d) (m+2)) (W : Input n d) (D : State n d) :=
  let E := (cyclePrune (listNetwork W) D).1
  if E ≠ D then E else
  let F := filterPins sub W D
  if F ≠ D then F else checkEvery sub w W D

theorem every_closed (W : Input n d) (w : Op (Fin d) m) (D : State n d) :
    ClosedInput w (every w D W) := by
  intro q h; obtain ⟨r,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp mem
  exact ((all_supersets ..).mp (by simpa [ordered] using hU)).2.2.2

theorem checkEvery_closed (sub : Subsolver n d) (W : Input n d)
    (dom : DomainsClosed (fun _ => w) D)
    (ok : ∀ z ∈ D, sub (every w D W) (pinAt D z) = true ↔ Sat (every w D W) (pinAt D z)) :
    DomainsClosed (fun _ => w) (checkEvery sub w W D) := by
  intro u a ha
  choose s hs eqn using fun j => (checkEvery_spec w W D ok u (a j)).mp (ha j)
  let y v := w (fun j => s j v)
  apply (checkEvery_spec w W D ok u (w a)).mpr
  exact ⟨y,⟨fun v => dom v _ (fun j => (hs j).1 v),fun r =>
    every_closed W w D _ (List.get_mem _ r) _ (fun j => (hs j).2 r)⟩,congrArg w (funext eqn)⟩

structure Checks (sub : Subsolver n d) (w : Op (Fin d) (m+2)) (W : Input n d) (D : State n d) : Prop where
  pins : ∀ u a, (u,a) ∈ D → (sub (query W D u) (queryDom (pairs W D) D u a) = true ↔
    Sat (query W D u) (queryDom (pairs W D) D u a))
  weak : OneConsistent (listNetwork W) D → ∀ z ∈ D, sub (every w D W) (pinAt D z) = true ↔ Sat (every w D W) (pinAt D z)

/-- A proper result may be imposed on the original network, since every
original solution also solves the current weakened network. -/
theorem regularDomains_spec (sub : Subsolver n d) (W : Input n d) (cl : ClosedInput w W)
    (dom : DomainsClosed (fun _ => w) D) (live : ∀ v, ∃ a, (v,a) ∈ D) (ok : Checks sub w W D) :
    let E := regularDomains sub w W D
    E ⊆ D ∧ DomainsClosed (fun _ => w) E ∧
    (∀ s, NetworkSolution (listNetwork W) D s → InDomain s E) ∧
    (E = D → CycleConsistent (listNetwork W) D ∧ Irreducible (listNetwork W) D ∧
      SolutionsSubdirect (listNetwork (every w D W)) D) := by
  unfold regularDomains; dsimp only
  split
  next ne =>
    exact ⟨FiniteDescent.subset _ (cyclePass_subset _) _,cyclePrune_closed (fun i => cl _ (W.get_mem i)) dom,
      fun s h => ((cyclePrune_solution_iff _ D s).mpr h).1,fun e => (ne e).elim⟩
  next fixed =>
    have cc := cyclePrune_consistent (listNetwork W) D
    rw [Classical.not_not.mp fixed] at cc
    split
    next ne =>
      exact ⟨Finset.filter_subset ..,filterPins_closed_at ok.pins cl dom,fun _ h v =>
        Finset.mem_filter.mpr ⟨h.1 v,(ok.pins _ _ (h.1 v)).mpr (query_original h v)⟩,fun e => (ne e).elim⟩
    next same =>
      have irr := passed_irreducible W D cc.1 live (fun u a ha =>
        (ok.pins u a ha).mp (Finset.mem_filter.mp ((Classical.not_not.mp same).ge ha)).2)
      exact ⟨Finset.filter_subset ..,checkEvery_closed sub W dom (ok.weak cc.1),
        fun s h => ((checkEvery_keeps w W D (ok.weak cc.1) s).mpr h).1,
        fun e => ⟨cc,irr,(checkEvery_fixed w W D (ok.weak cc.1)).mp e⟩⟩

end ZhukCSP.PolyWeakening
