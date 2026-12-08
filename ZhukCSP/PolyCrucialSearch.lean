import ZhukCSP.PolyCrucialCoverage

namespace ZhukCSP.PolyWeakening

open Search PolyIrreducibility

theorem frontier_closed {w : Op (Fin d) m} {D : State n d} {qs : Input n d}
    (cl : PolySolve.ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D)
    {M : Finset (Clause qs)} (sub : M ⊆ pool w D qs) : PolySolve.ClosedInput w (network M) := by
  intro q hq
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  have mem := sub (Finset.mem_filter.mp ((frontier_mem ..).mp hc)).1
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
  rcases Finset.mem_insert.mp hU with rfl | strict
  · intro x hx
    let mem (t) := @Finset.mem_filter _ ((qs.get i).Valid D) (fun _ => inferInstance) (qs.get i).rows t
    have row : (qs.get i).Valid D _ := (qs.get i).valid_closed (cl _ (qs.get_mem i)) dom (fun j => ((mem _).mp (hx j)).2)
    exact (mem _).mpr ⟨row.1,row⟩
  · exact ((all_supersets ..).mp strict).2.2.2

theorem lift_heap {w : Op (Fin d) (m+2)} {D : State n d} (P : PolyLaws.Parameters w D)
    (idem : Idempotent (sumOp (K := PolyMixed.Space P.p P.dim) (m+2))) (qs : Input n d)
    (cl : PolySolve.ClosedInput w qs) : HeapClosed {x | P.Lifts qs x} := by
  intro x hx y hy z hz
  let g : Fin (m+2) → PolyMixed.Space P.p P.dim := Fin.cons x (Fin.cons z (fun _ => y))
  have live : ∀ j, P.Lifts qs (g j) := Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩
  choose s rows label using live
  let t : DomainAssignment D := fun v => PolyLaws.domainOp P.closed v (fun j => s j v)
  refine ⟨t,fun r => cl _ (qs.get_mem r) (fun j => (s j).values ∘ (qs.get r).scope) (fun j => rows j r),?_⟩
  have heap := sum_heap_minor m idem x y z
  have eqn : (fun i b => ∑ j, g j i b) = x-y+z := by
    rw [← heap]; funext i b
    simp only [sumOp,Finset.sum_apply,g]
  intro v; funext i
  change (P.chart v).read (PolyLaws.domainOp P.closed v _) i = _
  rw [(P.chart v).law,← eqn,P.hom]
  exact Finset.sum_congr rfl (fun j _ => congrFun (label j v) i)

def coversAll {w : Op (Fin d) m} {D : State n d} (P : PolyLaws.Parameters w D) (sub : Subsolver n d)
    {qs : Input n d} (M : Finset (Clause qs)) : Bool :=
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  (PolyMixed.firstMiss (P.test sub (network M))).isNone

theorem coversAll_iff {w : Op (Fin d) (m+2)} {D : State n d} (P : PolyLaws.Parameters w D)
    (idem : Idempotent (sumOp (K := PolyMixed.Space P.p P.dim) (m+2))) {qs : Input n d}
    (cl : PolySolve.ClosedInput w qs) {M : Finset (Clause qs)} (le : M ⊆ pool w D qs)
    (sub : Subsolver n d) (ok : ∀ t, sub (network M) (P.pin t) = true ↔ Sat (network M) (P.pin t)) :
    coversAll P sub M = true ↔ ∀ x, P.Lifts (network M) x := by
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  have sp := P.test_spec _ sub ok
  have heap := lift_heap P idem _ (frontier_closed cl P.closed le)
  have sets : {x | P.test sub (network M) x = true} = {x | P.Lifts (network M) x} := Set.ext sp
  exact Option.isNone_iff_eq_none.trans ((PolyMixed.no_miss_iff _ (sets.symm ▸ heap)).trans (forall_congr' sp))

theorem search_coverage {w : Op (Fin d) (m+2)} {D : State n d} (P : PolyLaws.Parameters w D)
    (idem : Idempotent (sumOp (K := PolyMixed.Space P.p P.dim) (m+2))) (qs : Input n d)
    (cl : PolySolve.ClosedInput w qs) (sub : Subsolver n d)
    (ok : ∀ M ⊆ pool w D qs, ∀ t, sub (network M) (P.pin t) = true ↔ Sat (network M) (P.pin t))
    (miss : coversAll P sub (pool w D qs) = false) :
    let F := (crucial (coversAll P sub) (pool w D qs)).1
    ∀ r x, P.Lifts (single w D (network F) r) x :=
  individual_coverage P qs _ (fun _ le => coversAll_iff P idem cl le sub (ok _ le)) miss

end ZhukCSP.PolyWeakening
