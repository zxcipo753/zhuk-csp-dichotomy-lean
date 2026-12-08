import ZhukCSP.PolyInputLowerBound

namespace ZhukCSP.PolyInputLowerBound

/-- A deterministic bit-query computation. Local computation between probes
is free in this lower-bound model. -/
inductive Reader (L : Nat) where
  | ret (answer : Bool)
  | read (index : Fin L) (next : Bool → Reader L)

def Reader.eval (x : Fin L → Bool) : Reader L → Bool
  | .ret b => b
  | .read i next => (next (x i)).eval x

def Reader.path (x : Fin L → Bool) : Reader L → List (Fin L)
  | .ret _ => []
  | .read i next => i :: (next (x i)).path x

theorem Reader.agree (r : Reader L) (x y : Fin L → Bool)
    (same : ∀ i ∈ r.path x, x i = y i) : r.eval x = r.eval y := by
  induction r with
  | ret => rfl
  | read i next ih =>
    have atHead := same i (List.mem_cons_self)
    simp only [Reader.eval,← atHead]
    apply ih
    intro j mem; exact same j (List.mem_cons_of_mem _ mem)

/-- Against any proposed coefficient and degree, choose a single variable
and a single callback row. Every correct bit-query decision tree exceeds
the budget on its all-zero run, including trees with adaptive probes. -/
theorem every_reader_exceeds (c e : Nat) :
    ∃ L : Nat, ∀ r : Reader L,
      (∀ x, r.eval x = true ↔ Solvable template (callback x)) →
      c * (1+1+1)^e < (r.path (fun _ => false)).length := by
  obtain ⟨L,_,sat,lower⟩ := no_callback_bit_bound c e
  refine ⟨L,fun r correct => ?_⟩
  let zero : Fin L → Bool := fun _ => false
  let path := r.path zero
  have hit : r.eval zero = true := (correct _).mpr sat
  apply Nat.lt_of_lt_of_le (lower path.toFinset ?_) (List.toFinset_card_le path)
  intro x agree
  apply (correct _).mp
  rw [← r.agree zero x (fun i mem => (agree i (List.mem_toFinset.mpr mem)).symm)]
  exact hit

end ZhukCSP.PolyInputLowerBound
