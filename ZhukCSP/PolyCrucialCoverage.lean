import ZhukCSP.PolyWeakeningFrontier

namespace ZhukCSP.PolyWeakening

open Search

theorem frontier_mem {qs : Input n d} (M : Finset (Clause qs)) (c) :
    c ∈ frontier M ↔ c ∈ M.filter (fun b => minimal M b) := by simp [frontier,ordered]

def network {qs : Input n d} (M : Finset (Clause qs)) : Input n d := (frontier M).map tableOf

theorem network_spec {qs : Input n d} (M : Finset (Clause qs)) (s : Fin n → Fin d) :
    (∀ r, (listNetwork (network M) r).Satisfied s) ↔ ∀ c ∈ M, holds s c := by
  rw [← frontier_iff]
  constructor
  · intro all c hc
    have mem : tableOf c ∈ network M := List.mem_map.mpr ⟨c,hc,rfl⟩
    obtain ⟨r,e⟩ := List.mem_iff_get.mp mem
    exact (show (tableOf c).Satisfied s from e ▸ all r)
  · intro all r
    obtain ⟨c,hc,eqn⟩ := List.mem_map.mp ((network M).get_mem r)
    change ((network M).get r).Satisfied s; rw [← eqn]; exact all _ hc

/-- Deleting one frontier occurrence in the saturated pool provides a
witness for the paper's actual replacement by all strict weakenings. -/
theorem erase_implies_single {qs : Input n d} {w : Op (Fin d) m} {D : State n d}
    {M : Finset (Clause qs)} (sub : M ⊆ pool w D qs) (up : Upward (pool w D qs) M)
    (r : Fin (network M).length) :
    ∃ c ∈ M, minimal M c = true ∧ ∀ s : Fin n → Fin d,
      (∀ z ∈ M.erase c, holds s z) → ∀ j, (listNetwork (single w D (network M) r) j).Satisfied s := by
  let xs := frontier M
  let i : Fin xs.length := ⟨r.val,by simpa [network,xs] using r.isLt⟩
  let c := xs.get i
  have atI : (network M).get r = tableOf c := by rw [List.get_eq_getElem]; exact List.getElem_map ..
  have on : c ∈ M.filter (fun b => minimal M b) := (frontier_mem M c).mp (xs.get_mem i)
  have hc := Finset.mem_filter.mp on
  refine ⟨c,hc.1,hc.2,fun s sat j => ?_⟩
  have others (t : Fin (network M).length) (ne : t ≠ r) : ((network M).get t).Satisfied s := by
    let k : Fin xs.length := ⟨t.val,by simpa [network,xs] using t.isLt⟩
    let b := xs.get k
    have inM : b ∈ M.filter (fun z => minimal M z) := (frontier_mem M b).mp (xs.get_mem k)
    have nodup : xs.Nodup := by simp [xs,frontier,ordered]
    have diff : b ≠ c := fun e => ne (Fin.ext (congrArg (fun z : Fin xs.length => z.val) ((List.nodup_iff_injective_get.mp nodup) e)))
    have h := sat b (Finset.mem_erase.mpr ⟨diff,(Finset.mem_filter.mp inM).1⟩)
    have eqn : (network M).get t = tableOf b := by rw [List.get_eq_getElem]; exact List.getElem_map ..
    rw [eqn]; exact h
  let z := (single w D (network M) r).get j
  have mem : z ∈ single w D (network M) r := List.get_mem _ j
  change z.Satisfied s
  rcases List.mem_append.mp mem with before | after
  · rcases List.mem_append.mp before with before | middle
    · obtain ⟨t,e⟩ := List.mem_iff_get.mp before
      let hlen := t.isLt
      simp only [List.length_take] at hlen
      let a : Fin (network M).length := ⟨t.val,by omega⟩
      have hz : (network M).get a = z := by simpa [a] using e
      exact hz ▸ others a (fun eqn => by have := congrArg Fin.val eqn; dsimp [a] at this; omega)
    · rw [atI] at middle; exact weakened_frontier sub up hc.1 sat middle
  · obtain ⟨t,e⟩ := List.mem_iff_get.mp after
    have hlen := t.isLt
    simp only [List.length_drop] at hlen
    let a : Fin (network M).length := ⟨r.val+1+t.val,by omega⟩
    have hz : (network M).get a = z := by simpa [a] using e
    exact hz ▸ others a (fun eqn => by have := congrArg Fin.val eqn; dsimp [a] at this; omega)

/-- A terminal pool with an excluded parameter has the individual
single-constraint coverage required by Theorem 5.7. -/
theorem individual_coverage {w : Op (Fin d) m} {D : State n d} (P : PolyLaws.Parameters w D)
    (qs : Input n d) (full : Finset (Clause qs) → Bool)
    (spec : ∀ M ⊆ pool w D qs, full M = true ↔ ∀ x, P.Lifts (network M) x) (miss : full (pool w D qs) = false) :
    let F := (crucial full (pool w D qs)).1
    ∀ r x, P.Lifts (single w D (network F) r) x := by
  intro F r x
  obtain ⟨sub,_,minimalFull,_⟩ := crucial_spec full _ miss
  obtain ⟨c,hc,mc,step⟩ := erase_implies_single sub (crucial_upward full (pool w D qs)) r
  obtain ⟨y,hy,lab⟩ := (spec _ ((Finset.erase_subset ..).trans sub)).mp (minimalFull c hc mc) x
  exact ⟨y,step _ ((network_spec _ y.values).mp hy),lab⟩

end ZhukCSP.PolyWeakening
