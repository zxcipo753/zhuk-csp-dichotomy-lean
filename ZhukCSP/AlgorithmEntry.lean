import ZhukCSP.RestrictionPolicy

namespace ZhukCSP

/-- The extensional input to the solver, compiled from the atoms of a finite
relational CSP. The explicit row list is the input's ordinary enumeration. -/
def compileInstance {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) : Search.Input n d :=
  rows.map (fun j => atomTable T dec (I.atom j))

def Algorithm.decideInstance {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) (catalog : Search.Catalog n d)
    (charts : List (FieldChart (Fin n) (Fin d))) : Bool :=
  Algorithm.solve (compileInstance T dec I rows) catalog charts Finset.univ

theorem Algorithm.decideInstance_iff {S : Signature} (T : Template S (Fin d))
    (dec : ∀ r, DecidablePred (T.rel r)) (I : Instance S (Fin n)) (rows : List I.Row)
    (covers : ∀ j, j ∈ rows) (catalog : Search.Catalog n d) (charts) :
    Algorithm.decideInstance T dec I rows catalog charts = true ↔ Solvable T I := by
  rw [Algorithm.decideInstance,Algorithm.solve_iff]
  apply exists_congr; intro s
  constructor
  · intro h j
    have mem : atomTable T dec (I.atom j) ∈ compileInstance T dec I rows := List.mem_map.mpr ⟨j,covers j,rfl⟩
    obtain ⟨r,hr⟩ := List.mem_iff_get.mp mem
    exact (atomTable_correct T dec (I.atom j) s).mp (hr ▸ h.2 r)
  · intro h
    refine ⟨fun _ => Finset.mem_univ _,fun r => ?_⟩
    have mem := List.get_mem (compileInstance T dec I rows) r
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    change ((compileInstance T dec I rows).get r).Satisfied s
    rw [← e]; exact (atomTable_correct T dec (I.atom j) s).mpr (h j)

namespace FieldChart

/-- The chart includes one unary constraint per variable, also for isolated
variables. This is the field-operation bound for its compiled equation list. -/
theorem gaussian_bound [Fintype A] [DecidableEq A] (F : FieldChart (Fin n) A)
    (qs : List (Table (Fin n) A)) (D) (k : Nat) (arity : ∀ q ∈ qs, q.arity ≤ k) :
    let _ := F.prime
    (Gaussian.measuredSolve n (Gaussian.compileTables F.p (F.tables qs D))).2 ≤
      4*((qs.length+n)*F.p^(max k 1+1)+1)*(n+1)^2 := by
  let _ := F.prime
  have bound (q) (hq : q ∈ F.tables qs D) : q.arity ≤ max k 1 := by
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨old,listed,rfl⟩ := List.mem_map.mp h
      exact (arity old listed).trans (le_max_left ..)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h; exact le_max_right _ _
  simpa [tables] using Gaussian.affineCSP_field_bound F.p (max k 1) (F.tables qs D) bound

end FieldChart
end ZhukCSP
