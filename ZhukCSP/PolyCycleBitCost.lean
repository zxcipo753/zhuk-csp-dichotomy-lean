import ZhukCSP.PolyWeakeningDescent

namespace ZhukCSP.PolyCycleCost

open Search

/-- A different cost on each visit gives the identical sequence of states
whenever the state transformer agrees on the first projection. -/
theorem same_states [DecidableEq α] (s t : Finset α → Finset α × Nat)
    (hs : ∀ X, (s X).1 ⊆ X) (ht : ∀ X, (t X).1 ⊆ X)
    (eqn : ∀ X, (s X).1 = (t X).1) (X) :
    (FiniteDescent.run s hs X).1 = (FiniteDescent.run t ht X).1 := by
  induction X using FiniteDescent.run.induct s hs with
  | case1 X next h =>
    have stop : (t X).1 = X := (eqn X).symm.trans h
    rw [FiniteDescent.run,dite_eq_left h,FiniteDescent.run,dite_eq_left stop]
  | case2 X next ne ih =>
    have more : (t X).1 ≠ X := fun h => ne ((eqn X).trans h)
    conv_lhs => rw [FiniteDescent.run,dite_eq_right ne]
    conv_rhs => rw [FiniteDescent.run,dite_eq_right more]
    dsimp only; rw [← eqn X]; exact ih

/-- Binary addresses cover a dense pair matrix and the scoped row tables.
A word charge includes address arithmetic, a comparison, a fetch and a
write. Table membership may scan all rows. Variable and colour identifiers
are read or written in the same word format. -/
def word (N m k r : Nat) := 16*(1+Nat.log2 ((N+1)^2+(m+1)*(k+1)*(r+1)+1))

/-- For each ordered pair, visit each constraint and pair of columns.
For each possible tuple, scan the stored rows, compare columns, check
repeated variables and look up domain membership. -/
def seedCharge (N m k r : Nat) :=
  (N+1)^2*(m+1)*(k+1)^4*(r+1)^2*(N+1)*word N m k r

/-- For each surviving pair, test each possible intermediate variable
and colour. A membership search in a pair list inspects at most H pairs.
The second term covers writing the output and comparing the two lists. -/
def pairCharge (H N price : Nat) := (H+1)*(N+1)*(2*H+3)*price + (H+1)^2*price

theorem step_subset [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (R : PairState V A) :
    pairStep R ⊆ R := Finset.filter_subset ..

def meteredPairs (R : PairState (Fin n) (Fin d)) (price : Nat) :=
  FiniteDescent.run (fun T => (pairStep T,pairCharge T.card (n*d) price))
    step_subset R

theorem pairs_agree (R : PairState (Fin n) (Fin d)) (price) : (meteredPairs R price).1 = (pairClose R).1 :=
  same_states (fun T => (pairStep T,pairCharge T.card (n*d) price)) (fun T => (pairStep T,1)) _ _ (fun _ => rfl) R

theorem pairs_bits (R : PairState (Fin n) (Fin d)) {B} (h : R.card ≤ B) (price) :
    (meteredPairs R price).2 ≤ (B+1)*pairCharge B (n*d) price := by
  apply (FiniteDescent.cost_le _ _ R _ ?_).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1))
  intro T hT; have card := (Finset.card_le_card hT).trans h
  change pairCharge T.card _ _ ≤ _
  unfold pairCharge; gcongr

def meteredPass (qs : Input n d) (k : Nat) (D : State n d) :=
  let N := n*d
  let r := d^k
  let c := word N qs.length k r
  let pairs := meteredPairs (pairSeed (listNetwork qs) D) c
  (D.filter (fun z => (z,z) ∈ pairs.1),seedCharge N qs.length k r + pairs.2 + (N+1)^3*c)

def metered (qs : Input n d) (k : Nat) (_arity : ∀ q ∈ qs, q.arity ≤ k) (D : State n d) :=
  FiniteDescent.run (meteredPass qs k) (fun _ => Finset.filter_subset ..) D

theorem cycle_agree (qs : Input n d) (k : Nat) (arity : ∀ q ∈ qs, q.arity ≤ k) (D : State n d) :
    (metered qs k arity D).1 = (cyclePrune (listNetwork qs) D).1 := by
  apply same_states
  intro X; simp only [meteredPass,cyclePass,pairs_agree]

def bound (n m d k : Nat) :=
  let N := n*d
  let r := d^k
  let c := word N m k r
  (N+1)*(seedCharge N m k r + (N^2+1)*pairCharge (N^2) N c + (N+1)^3*c)

theorem cycle_bits (qs : Input n d) (k : Nat) (arity : ∀ q ∈ qs, q.arity ≤ k) (D : State n d) :
    (metered qs k arity D).2 ≤ bound n qs.length d k := by
  have size (E : State n d) : E.card ≤ n*d := by simpa using E.card_le_univ
  unfold bound
  apply (FiniteDescent.cost_le _ _ D _ ?_).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (size D) 1))
  intro E _
  have h := (pairSeed_card (listNetwork qs) E).trans (Nat.pow_le_pow_left (size E) 2)
  exact Nat.add_le_add_right (Nat.add_le_add_left (pairs_bits _ h _) _) _

theorem cycle_solution_iff (qs : Input n d) (k) (arity : ∀ q ∈ qs, q.arity ≤ k) (D : State n d) (s) :
    NetworkSolution (listNetwork qs) (metered qs k arity D).1 s ↔ NetworkSolution (listNetwork qs) D s := by
  rw [cycle_agree]; exact cyclePrune_solution_iff ..

end ZhukCSP.PolyCycleCost
