import ZhukCSP.PrimLoops
import ZhukCSP.PairClosure

namespace ZhukCSP.Stored
open Prim

/-- Rows are indexed by CSP variables, columns by carrier values. -/
abbrev Board (n d : Nat) (α : Type) := Vector (Vector α d) n
abbrev Point (n d : Nat) := Fin n × Fin d
abbrev PairBoard (n d : Nat) := Board n d (Board n d Bool)

def atCell (v : Board n d α) (z : Point n d) := Prim.seq (Prim.read v z.1) fun row => Prim.read row z.2

def board (n d : Nat) (f : Point n d → Prim α) : Prim (Board n d α) :=
  Prim.tabulate n fun i => Prim.tabulate d fun j => f (i,j)

theorem at_board (f : Point n d → Prim α) (z : Point n d) :
    (atCell (board n d f).1 z).1 = (f z).1 := by
  change (((board n d f).1.get z.1).get z.2) = _
  rw [board, Prim.tabulate_get, Prim.tabulate_get]

def boardBound (n d b : Nat) := 2+n*(2+d*(b+5)+5)

theorem board_cost (f : Point n d → Prim α) (B : Nat) (h : ∀ z, (f z).2 ≤ B) :
    (board n d f).2 ≤ boardBound n d B :=
  Prim.tabulate_cost _ _ (fun i => Prim.tabulate_cost _ _ (fun j => h (i,j)))

def pairAt (R : PairBoard n d) (x y : Point n d) : Prim Bool :=
  Prim.seq (atCell R x) fun row => atCell row y

def tabPairs (n d : Nat) (f : Point n d → Point n d → Prim Bool) : Prim (PairBoard n d) :=
  board n d fun x => board n d (f x)

theorem pairAt_tab (f : Point n d → Point n d → Prim Bool) (x y) :
    (pairAt (tabPairs n d f).1 x y).1 = (f x y).1 := by
  change (atCell (atCell (board n d _).1 x).1 y).1 = _
  rw [at_board, at_board]

theorem tabPairs_cost (f : Point n d → Point n d → Prim Bool) (B) (h : ∀ x y, (f x y).2 ≤ B) :
    (tabPairs n d f).2 ≤ boardBound n d (boardBound n d B) :=
  board_cost _ _ (fun i => board_cost _ _ (h i))

/-- Membership in the set interpreted by the stored bits is used only in proofs. -/
def pairSet (R : PairBoard n d) : PairState (Fin n) (Fin d) :=
  Finset.univ.filter (fun p => (pairAt R p.1 p.2).1 = true)

@[simp] theorem pairSet_mem (R : PairBoard n d) (x y : Point n d) :
    (x,y) ∈ pairSet R ↔ (pairAt R x y).1 = true := by simp [pairSet]

/-- Each retained pair must factor through some colour at every intermediate
variable. All four coordinates of each tested bit are physical array reads. -/
def pairTest (R : PairBoard n d) (x y : Point n d) : Prim Bool :=
  Prim.both (pairAt R x y) fun _ =>
    Prim.every n fun i => Prim.someIndex d fun j =>
      Prim.both (pairAt R x (i,j)) fun _ => pairAt R (i,j) y

def tighten (R : PairBoard n d) : Prim (PairBoard n d) := tabPairs n d (pairTest R)

theorem tighten_spec (R : PairBoard n d) : pairSet (tighten R).1 = pairStep (pairSet R) := by
  ext ⟨x,y⟩
  simp only [pairSet_mem, tighten, pairAt_tab, pairTest, Prim.both_spec, Prim.every_spec,
    Prim.someIndex_spec, pairStep, Finset.mem_filter]

def tightenBound (n d : Nat) := boardBound n d (boardBound n d (5 + (1+n*(2+d*15+5))))

theorem tighten_cost (R : PairBoard n d) : (tighten R).2 ≤ tightenBound n d := by
  apply tabPairs_cost
  intro x y
  let h (i : Fin n) (j : Fin d) := Prim.both (pairAt R x (i,j)) fun _ => pairAt R (i,j) y
  have hc (i j) : (h i j).2 ≤ 9 := Prim.both_cost .. 
  have e := Prim.every_cost (fun i => Prim.someIndex d (h i)) (2+d*15)
    (fun i => Prim.someIndex_cost _ 9 (hc i))
  have b := Prim.both_cost (pairAt R x y) (fun _ => Prim.every n fun i => Prim.someIndex d (h i))
  exact b.trans (Nat.add_le_add_left e 5)

private theorem fixed_iterations (f : X → Prim X) (rep : X → Y) (g : Y → Y)
    (agree : ∀ x, rep (f x).1 = g (rep x)) {y : Y} (hy : g y = y)
    (k : Nat) (x : X) (hx : rep x = y) : rep (Prim.iterate f k x).1 = y := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih _ ((agree x).trans ((congrArg g hx).trans hy))

/-- A finite descending pass reaches the same fixed point when it runs for
a known capacity instead of comparing full arrays at each pass. -/
theorem bounded_descent [DecidableEq Y] (f : X → Prim X) (rep : X → Finset Y)
    (g : Finset Y → Finset Y × Nat) (shrinks : ∀ D, (g D).1 ⊆ D)
    (agree : ∀ x, rep (f x).1 = (g (rep x)).1)
    (k : Nat) (x : X) (hk : (rep x).card ≤ k) :
    rep (Prim.iterate f k x).1 = (FiniteDescent.run g shrinks (rep x)).1 := by
  by_cases fixed : (g (rep x)).1 = rep x
  · rw [FiniteDescent.run, dite_eq_left fixed]
    exact fixed_iterations f rep (fun z => (g z).1) agree fixed k x rfl
  · induction k generalizing x with
    | zero =>
      have emp : rep x = ∅ := Finset.card_eq_zero.mp (by omega)
      exact (fixed (Finset.Subset.antisymm (shrinks _) (emp ▸ Finset.empty_subset _))).elim
    | succ k ih =>
      have small := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨shrinks _,fixed⟩)
      rw [FiniteDescent.run, dite_eq_right fixed]
      rw [Prim.iterate_step, ← agree x]
      by_cases stable : (g (rep (f x).1)).1 = rep (f x).1
      · rw [FiniteDescent.run, dite_eq_left stable]
        exact fixed_iterations f rep (fun z => (g z).1) agree stable k _ rfl
      · apply ih _ _ stable
        rw [agree]; omega

/-- Capacity and execution are computed separately. The two multiplications
in the capacity calculation are also instructions in the returned count. -/
def closePairs (R : PairBoard n d) : Prim (PairBoard n d) := do
  let points ← Prim.mul n d
  let cells ← Prim.mul points points
  Prim.iterate tighten cells R

theorem closePairs_spec (R : PairBoard n d) : pairSet (closePairs R).1 = (pairClose (pairSet R)).1 := by
  have sub {V A} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (D : PairState V A) : pairStep D ⊆ D :=
    Finset.filter_subset ..
  change pairSet (Prim.iterate tighten ((n*d)*(n*d)) R).1 = _
  apply bounded_descent tighten pairSet (fun D => (pairStep D,1)) sub tighten_spec
  simpa [Point] using (pairSet R).card_le_univ

theorem closePairs_cost (R : PairBoard n d) :
    (closePairs R).2 ≤ 3 + (n*d)*(n*d)*(tightenBound n d+4) := by
  have h := Prim.iterate_cost tighten ((n*d)*(n*d)) R _ tighten_cost
  change 1+(1+(Prim.iterate tighten ((n*d)*(n*d)) R).steps) ≤ _
  omega

end ZhukCSP.Stored
