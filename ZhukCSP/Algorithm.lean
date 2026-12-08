import ZhukCSP.SearchCuts

namespace ZhukCSP.Algorithm

open Search

def nonlinear : Option CutKind → Bool
  | some .binary | some .central | some .pc => true
  | _ => false

abbrev Guard (n d : Nat) := State n d → Move n d → Bool

/-- The only licence to discard the complementary branch is a local
nonlinear restriction theorem on the current cycle-consistent instance. -/
def SafeGuard (qs : Input n d) (guard : Guard n d) :=
  ∀ D c, CycleConsistent (listNetwork qs) D → nonlinear c.kind = true → guard D c = true →
    Sat qs D → Sat qs (side D c true)

theorem check_both_safe (qs : Input n d) : SafeGuard qs (fun _ _ => false) := by
  intro _ _ _ _ impossible; contradiction

def tryCharts (qs : Input n d) (D : State n d) : List (FieldChart (Fin n) (Fin d)) → Option Bool
  | [] => none
  | F :: rest => (F.attempt qs D).orElse (fun _ => tryCharts qs D rest)

theorem tryCharts_correct (qs : Input n d) (D : State n d) (fs) {b} (h : tryCharts qs D fs = some b) :
    b = true ↔ Sat qs D := by
  induction fs with
  | nil => contradiction
  | cons f fs ih =>
    cases e : f.attempt qs D with
    | none => exact ih (by simpa [tryCharts,e] using h)
    | some v =>
      have eq : v = b := Option.some.inj (by simpa [tryCharts,e] using h)
      exact eq ▸ f.attempt_correct qs D e

inductive Step (D : State n d) where
  | done (answer : Bool)
  | cut (choice : {c // Movable D c})

def prepare (qs : Input n d) (catalog : Catalog n d) (charts : List (FieldChart (Fin n) (Fin d)))
    (D : State n d) : Step D := Id.run do
  if !locallyInhabited qs D then return .done false
  let moves := proposals catalog D
  if let some c := select D (moves.filter (fun c => c.kind == some .binary || c.kind == some .central)) then
    return .cut c
  if let some c := select D (moves.filter (fun c => c.kind == some .pc)) then return .cut c
  if let some b := tryCharts qs D charts then return .done b
  if let some c := select D ((moves.filter (fun c => c.kind == some .affine)) ++ singles n d) then return .cut c
  return .done true

def Step.Correct (qs : Input n d) {D : State n d} : Step D → Prop
  | .done b => b = true ↔ Sat qs D
  | .cut _ => True

theorem prepare_leaf (qs : Input n d) (catalog : Catalog n d) (charts) (D) :
    Step.Correct qs (prepare qs catalog charts D) := by
  unfold prepare; dsimp only [Id.run,pure,Bind.bind]
  split
  next h =>
    change false = true ↔ _
    exact ⟨by simp,fun sat => by simp [local_of_solution sat] at h⟩
  next live =>
    split
    next => trivial
    next =>
      split
      next => trivial
      next =>
        split
        next b e => exact tryCharts_correct qs D charts e
        next =>
          split
          next => trivial
          next e =>
            let ls := ((proposals catalog D).filter (fun c => c.kind == some .affine)) ++ singles n d
            have no : select D ls = none := by
              cases eqn : select D ls with
              | none => rfl
              | some c => exact (e c eqn).elim
            exact ⟨fun _ => singleton_leaf qs D (fun c hc => select_none D _ no c (List.mem_append_right _ hc))
              (by simpa using live),fun _ => rfl⟩

structure Result where
  answer : Bool
  nodes : Nat
  passes : Nat
  forkDepth : Nat
  deriving Repr

def one (cost : Nat) (r : Result) : Result :=
  ⟨r.answer,r.nodes+1,cost+r.passes,r.forkDepth⟩

def two (cost : Nat) (l r : Result) : Result :=
  ⟨r.answer,1+l.nodes+r.nodes,cost+l.passes+r.passes,1+max l.forkDepth r.forkDepth⟩

def advance (cost : Nat) (D : State n d) (stage : Step D) (guard : Guard n d)
    (recur : State n d → Result) : Result :=
  match stage with
  | .done b => ⟨b,1,cost,0⟩
  | .cut ⟨c,_⟩ =>
    let left := recur (side D c true)
    if left.answer || (nonlinear c.kind && guard D c) then one cost left else
      two cost left (recur (side D c false))

/-- Test the retained side first. A second recursive call is needed exactly
when the first failed and the cut has no verified one-sided licence. The
fuel is an upper bound on the number of remaining variable–value deletions. -/
def run (qs : Input n d) (catalog : Catalog n d) (charts : List (FieldChart (Fin n) (Fin d)))
    (guard : Guard n d) : Nat → State n d → Result
  | 0, _ => ⟨false,0,0,0⟩
  | fuel+1, D =>
    let pruned := cyclePrune (listNetwork qs) D
    advance pruned.2 pruned.1 (prepare qs catalog charts pruned.1) guard (run qs catalog charts guard fuel)

theorem run_correct (qs : Input n d) (catalog : Catalog n d) (charts) (guard)
    (safe : SafeGuard qs guard) (fuel) (D : State n d) (budget : D.card < fuel) :
    (run qs catalog charts guard fuel D).answer = true ↔ Sat qs D := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    let E := (cyclePrune (listNetwork qs) D).1
    have sub : E ⊆ D := FiniteDescent.subset (cyclePass _) (cyclePass_subset _) D
    have satEq : Sat qs E ↔ Sat qs D := exists_congr (cyclePrune_solution_iff _ D)
    apply Iff.trans _ satEq
    have leaf := prepare_leaf qs catalog charts E
    change (advance _ E (prepare qs catalog charts E) guard (run qs catalog charts guard fuel)).answer = true ↔ _
    cases eqn : prepare qs catalog charts E with
    | done b =>
      change b = true ↔ _
      simpa only [eqn,Step.Correct] using leaf
    | cut choice =>
      obtain ⟨c,hc⟩ := choice
      have bound (b) : (side E c b).card < fuel := by
        have h := side_card_lt E c hc b; have le := Finset.card_le_card sub; omega
      have left := ih _ (bound true)
      have right := ih _ (bound false)
      simp only [advance]
      split
      next succ =>
        change _ = true ↔ _
        constructor
        · intro h; exact (split_sat qs E c).mpr (Or.inl (left.mp h))
        · intro h
          rcases Bool.or_eq_true_iff.mp succ with yes | g
          · exact yes
          · obtain ⟨nl,en⟩ := Bool.and_eq_true_iff.mp g
            exact left.mpr (safe E c (cyclePrune_consistent ..) nl en h)
      next fail =>
        have miss : ¬ Sat qs (side E c true) := fun h => fail (Bool.or_eq_true_iff.mpr (Or.inl (left.mpr h)))
        exact right.trans ⟨fun h => (split_sat ..).mpr (Or.inr h),fun h => ((split_sat ..).mp h).resolve_left miss⟩

def solveWith (qs : Input n d) (catalog : Catalog n d) (charts) (guard : Guard n d) (D : State n d) :=
  (run qs catalog charts guard (D.card+1) D).answer

/-- A total executable entry point. For an uncertified nonlinear cut it
searches both sides if necessary. -/
def solve (qs : Input n d) (catalog : Catalog n d) (charts) (D : State n d) :=
  solveWith qs catalog charts (fun _ _ => false) D

theorem solve_iff (qs : Input n d) (catalog : Catalog n d) (charts) (D) :
    solve qs catalog charts D = true ↔ Sat qs D :=
  run_correct qs catalog charts _ (check_both_safe qs) _ D (Nat.lt_succ_self _)

theorem sound (qs : Input n d) (catalog : Catalog n d) (charts) (D) :
    solve qs catalog charts D = true → Sat qs D := (solve_iff ..).mp

theorem complete (qs : Input n d) (catalog : Catalog n d) (charts) (D) :
    Sat qs D → solve qs catalog charts D = true := (solve_iff ..).mpr

end ZhukCSP.Algorithm
