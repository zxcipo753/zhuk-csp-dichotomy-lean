import ZhukCSP.PolySolveStep
import ZhukCSP.PolyNonlinked
import ZhukCSP.AlgorithmEntry
import ZhukCSP.PolyAffineSystems

namespace ZhukCSP.PolySolve

open Search PolyPreprocess

/-- Same-domain work follows a single chain of reductions. An unhandled
leaf or exhausted fuel propagates an explicit unknown result. -/
def loop (next : State n d → Action n d) : Nat → State n d → Option Bool
  | 0, _ => none
  | k+1, D => match next D with
    | .answer b => some b
    | .reduce E => loop next k E
    | .unresolved => none

theorem loop_correct {qs : Input n d} (next : State n d → Action n d)
    (valid : ∀ D, (next D).Valid qs D) (k D b) (h : loop next k D = some b) :
    b = true ↔ Sat qs D := by
  induction k generalizing D with
  | zero => contradiction
  | succ k ih =>
    have spec := valid D
    cases eqn : next D with
    | answer c =>
      have e : c = b := Option.some.inj (by simpa only [loop,eqn] using h)
      exact e ▸ (eqn ▸ spec : (Action.answer c).Valid qs D)
    | reduce E =>
      exact (ih E (by simpa only [loop,eqn] using h)).trans (eqn ▸ spec : (Action.reduce E).Valid qs D)
    | unresolved => simp [loop,eqn] at h

def closedTest (w : Op (Fin d) m) (q : Table (Fin n) (Fin d)) : Bool :=
  decide (∀ (x : Fin m → Tuple (Fin d) q.arity), (∀ j, x j ∈ q.rows) →
    (fun i => w (fun j => x j i)) ∈ q.rows)

def withComponents (sub : Worker n d) (qs : Input n d) (D : State n d) : Action n d → Action n d
  | .answer b => .answer b
  | .reduce E => .reduce E
  | .unresolved =>
    match PolyNonlinked.solve sub qs D (fun _ _ => true) with
    | some b => .answer b
    | none => .unresolved

theorem withComponents_valid {sub : Worker n d} (hs : Correct sub) {qs : Input n d} {D : State n d}
    (a : Action n d) (h : a.Valid qs D) : (withComponents sub qs D a).Valid qs D := by
  cases a with
  | answer | reduce => exact h
  | unresolved =>
    unfold withComponents
    cases eqn : PolyNonlinked.solve sub qs D (fun _ _ => true) with
    | none => trivial
    | some b =>
      have spec := PolyNonlinked.solve_correct hs _ eqn
      change b = true ↔ Sat qs D
      simpa only [PolyCheckTuple.pinned,Finset.filter_true] using spec

def layer (sub : Worker n d) (tab : TableOf d) (w : Op (Fin d) m)
    (charts : List (FieldChart (Fin n) (Fin d))) : Worker n d := fun qs D =>
  if qs.all (closedTest w) then loop (fun E => withComponents sub qs E (step sub qs E tab w charts)) (D.card+1) D else none

def search (tab : TableOf d) (w : Op (Fin d) m) (charts : List (FieldChart (Fin n) (Fin d))) :
    Nat → Worker n d
  | 0 => fun _ _ => none
  | k+1 => layer (search tab w charts k) tab w charts

theorem search_correct {tab : TableOf d} {w : Op (Fin d) m} (good : ValidTable w tab)
    (hw : SpecialWNU w) (laws : NonlinearSafeRestriction w) (charts) (rank : Nat) :
    Correct (search (n := n) tab w charts rank) := by
  induction rank with
  | zero => intro _ _ _ h; contradiction
  | succ k ih =>
    intro qs D b h
    change layer _ _ _ _ qs D = some b at h
    unfold layer at h
    split at h
    next closed =>
      have cl (q) (mem : q ∈ qs) : q.ClosedRows (fun _ => w) := by
        unfold Table.ClosedRows; exact of_decide_eq_true (List.all_eq_true.mp closed q mem : closedTest w q = true)
      exact loop_correct _ (fun E => withComponents_valid ih _ (step_valid ih qs E good hw laws cl charts)) _ _ _ h
    next => contradiction

def tryDecide {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) (tab : TableOf d) (w : Op (Fin d) m) (charts) :=
  search tab w charts (d+1) (compileInstance T dec I rows) Finset.univ

theorem compiled_iff {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) (covers : ∀ j, j ∈ rows) :
    Sat (compileInstance T dec I rows) Finset.univ ↔ Solvable T I := by
  apply exists_congr; intro s
  constructor
  · intro h j
    have mem : atomTable T dec (I.atom j) ∈ compileInstance T dec I rows :=
      List.mem_map.mpr ⟨j,covers j,rfl⟩
    obtain ⟨r,eqn⟩ := List.mem_iff_get.mp mem
    exact (atomTable_correct T dec _ s).mp (eqn ▸ h.2 r)
  · intro h
    refine ⟨fun _ => Finset.mem_univ _,fun r => ?_⟩
    obtain ⟨j,_,eqn⟩ := List.mem_map.mp ((compileInstance T dec I rows).get_mem r)
    change ((compileInstance T dec I rows).get r).Satisfied s
    rw [← eqn]
    exact (atomTable_correct T dec _ s).mpr (h j)

theorem tryDecide_correct {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) (covers : ∀ j, j ∈ rows)
    {tab : TableOf d} {w : Op (Fin d) m} (good : ValidTable w tab) (hw : SpecialWNU w)
    (laws : NonlinearSafeRestriction w) (charts) {b} (h : tryDecide T dec I rows tab w charts = some b) :
    b = true ↔ Solvable T I :=
  (search_correct good hw laws charts _ _ _ b h).trans (compiled_iff T dec I rows covers)

end ZhukCSP.PolySolve
