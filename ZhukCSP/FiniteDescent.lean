import Mathlib.Data.Finset.Card

namespace ZhukCSP.FiniteDescent

variable {α : Type} [DecidableEq α]

/-- Repeated deletion with a cost supplied by the individual pass. The equality
test at the fixed point is executed once and its pass is included in the count. -/
def run (step : Finset α → Finset α × Nat) (sub : ∀ S, (step S).1 ⊆ S) (S : Finset α) :
    Finset α × Nat :=
  let next := step S
  if _h : next.1 = S then (S,next.2) else
    let rest := run step sub next.1
    (rest.1,next.2 + rest.2)
termination_by S.card
decreasing_by exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub _,_h⟩)

variable (step : Finset α → Finset α × Nat) (sub : ∀ S, (step S).1 ⊆ S)

theorem fixed (S) : (step (run step sub S).1).1 = (run step sub S).1 := by
  induction S using run.induct step sub with
  | case1 S next eqn => rw [run,dite_eq_left eqn]; exact eqn
  | case2 S next ne ih => rw [run,dite_eq_right ne]; exact ih

theorem subset (S) : (run step sub S).1 ⊆ S := by
  induction S using run.induct step sub with
  | case1 S next eqn => rw [run,dite_eq_left eqn]
  | case2 S next ne ih => rw [run,dite_eq_right ne]; exact ih.trans (sub _)

theorem invariant (P : Finset α → Prop) (keep : ∀ S, P S → P (step S).1) (S) (h : P S) :
    P (run step sub S).1 := by
  induction S using run.induct step sub with
  | case1 S next eqn => rw [run,dite_eq_left eqn]; exact h
  | case2 S next ne ih => rw [run,dite_eq_right ne]; exact ih (keep S h)

theorem cost_le (S : Finset α) (b : Nat) (cost : ∀ T ⊆ S, (step T).2 ≤ b) :
    (run step sub S).2 ≤ (S.card+1)*b := by
  induction S using run.induct step sub with
  | case1 S next eqn =>
    rw [run,dite_eq_left eqn]; exact (cost S (Finset.Subset.refl _)).trans (by rw [Nat.add_mul,Nat.one_mul]; omega)
  | case2 S next ne ih =>
    rw [run,dite_eq_right ne]
    have smaller := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub S,ne⟩)
    calc
      _ ≤ b + (((step S).1.card+1)*b) :=
        Nat.add_le_add (cost S (Finset.Subset.refl _)) (ih (fun T h => cost T (h.trans (sub S))))
      _ ≤ b + S.card*b := Nat.add_le_add_left (Nat.mul_le_mul_right _ smaller) _
      _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

end ZhukCSP.FiniteDescent
