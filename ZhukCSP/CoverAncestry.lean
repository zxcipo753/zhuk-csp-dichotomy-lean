import Mathlib.Data.Set.Finite.Lattice

namespace ZhukCSP

/-- The variable genealogy of 8.29. Depth increases as strength decreases.
Date zero is the initial finite stage. Friendship includes equality. -/
structure CoverHistory (X : Type) where
  born : X → Nat
  depth : X → Nat
  parent : X → X
  friend : X → X → Prop
  refl : ∀ x, friend x x
  symm : ∀ {x y}, friend x y → friend y x
  earlier : ∀ x, 0 < born x → born (parent x) < born x
  stronger : ∀ x, 0 < born x → depth (parent x) < depth x
  oldFriend : ∀ {x y}, born y < born x → friend x y → friend (parent x) y
  sameDate : ∀ {x y}, 0 < born x → born x = born y → friend x y → friend (parent x) (parent y)
  stageFinite : ∀ t, {x | born x ≤ t}.Finite
  locallyFinite : ∀ x, {y | friend x y}.Finite

namespace CoverHistory

variable (H : CoverHistory X)

/-- Closest ancestor already present at a given time. -/
def past (t : Nat) (x : X) : X :=
  if _h : t < H.born x then past t (H.parent x) else x
termination_by H.born x
decreasing_by exact H.earlier x (by omega)

theorem past_old {x t} (h : H.born x ≤ t) : H.past t x = x := by
  rw [past,dite_eq_right (by omega)]

theorem past_new {x t} (h : t < H.born x) : H.past t x = H.past t (H.parent x) := by
  rw [past,dite_eq_left h]

theorem past_depth (t x) : H.depth (H.past t x) ≤ H.depth x := by
  induction x using (measure H.born).wf.induction with
  | h x ih =>
    by_cases newer : t < H.born x
    · rw [H.past_new newer]
      exact (ih _ (H.earlier x (by omega))).trans (H.stronger x (by omega)).le
    · rw [H.past_old (by omega)]

theorem new_depth {t x} (newer : t < H.born x) : H.depth (H.past t x) < H.depth x := by
  rw [H.past_new newer]
  exact lt_of_le_of_lt (H.past_depth ..) (H.stronger x (by omega))

theorem past_before_birth {x} (h : 0 < H.born x) : H.past (H.born x-1) x = H.parent x := by
  rw [H.past_new (by omega),H.past_old (by have := H.earlier x h; omega)]

/-- Retraction to each earlier time preserves friendship. In particular a
path projects to a path, even when several consecutive vertices coalesce. -/
theorem past_friend (t : Nat) (x y : X) (edge : H.friend x y) :
    H.friend (H.past t x) (H.past t y) := by
  by_cases old : H.born x ≤ t ∧ H.born y ≤ t
  · simpa only [H.past_old old.1,H.past_old old.2] using edge
  rcases lt_trichotomy (H.born x) (H.born y) with lt | eq | gt
  · have newY : t < H.born y := by omega
    rw [H.past_new newY]
    exact past_friend t x (H.parent y) (H.symm (H.oldFriend lt (H.symm edge)))
  · have newX : t < H.born x := by omega
    rw [H.past_new newX,H.past_new (x := y) (by omega)]
    exact past_friend t (H.parent x) (H.parent y) (H.sameDate (by omega) eq edge)
  · have newX : t < H.born x := by omega
    rw [H.past_new newX]
    exact past_friend t (H.parent x) y (H.oldFriend gt edge)
termination_by H.born x + H.born y
decreasing_by all_goals first
  | exact Nat.add_lt_add_left (H.earlier y (by omega)) _
  | exact Nat.add_lt_add (H.earlier x (by omega)) (H.earlier y (by omega))
  | exact Nat.add_lt_add_right (H.earlier x (by omega)) _

inductive Chain (H : CoverHistory X) (k : Nat) (x : X) : X → Prop
  | here : Chain H k x x
  | step {y z} : Chain H k x y → H.friend y z → H.depth y ≤ k → H.depth z ≤ k → Chain H k x z

theorem Chain.join {H : CoverHistory X} {k x y z} (h : H.Chain k x y) (g : H.Chain k y z) :
    H.Chain k x z := by induction g with | here => exact h | step _ e a b ih => exact ih.step e a b

theorem Chain.reverse {H : CoverHistory X} {k x y} (h : H.Chain k x y) : H.Chain k y x := by
  induction h with
  | here => exact .here
  | step _ e a b ih => exact (Chain.here.step (H.symm e) b a).join ih

theorem Chain.ancestor {H : CoverHistory X} {k x y} (h : H.Chain k x y) (t : Nat) :
    H.Chain k (H.past t x) (H.past t y) := by
  induction h with
  | here => exact .here
  | step _ e a b ih => exact ih.step (H.past_friend t _ _ e) ((H.past_depth ..).trans a) ((H.past_depth ..).trans b)

end CoverHistory
end ZhukCSP
