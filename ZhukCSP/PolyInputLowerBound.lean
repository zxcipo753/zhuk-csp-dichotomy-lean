import ZhukCSP.PolySolve

namespace ZhukCSP.PolyInputLowerBound

/-- Count the true bits and the probes. Each invocation of the argument
reads the indicated input bit once. -/
def scan (x : Fin L → Bool) : List (Fin L) → Nat × Nat
  | [] => (0,0)
  | i::tail =>
    let bit := x i
    let rest := scan x tail
    (bit.toNat+rest.1,rest.2+1)

theorem scan_spec (x : Fin L → Bool) (is : List (Fin L)) :
    scan x is = ((is.filter x).length,is.length) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    cases h : x i <;> simp [scan,ih,h,Nat.add_comm]

def evenBits (x : Fin L → Bool) : Bool :=
  decide ((scan x (List.finRange L)).1 % 2 = 0)

private def signature : Signature := { Sym := Bool, ar := fun _ => 1 }
def template : Template signature (Fin 1) where rel b _ := b = true

def callback (x : Fin L → Bool) : Instance signature (Fin 1) where
  Row := Unit
  atom _ := .rel (evenBits x) (fun _ => 0)

theorem callback_sat (x : Fin L → Bool) :
    Solvable template (callback x) ↔ evenBits x = true := by
  exact ⟨fun ⟨_,valid⟩ => valid (),fun hit => ⟨fun _ => 0,fun _ => hit⟩⟩

/-- This is a fixed WNU template even though its instance reader may
depend on arbitrarily many bits. -/
theorem callback_wnu : ∃ w : Op (Fin 1) 2, Poly template w ∧ IsWNU w := by
  refine ⟨fun _ => 0,?_,by unfold IsWNU Idempotent; decide⟩
  intro b x h
  exact h 0

private theorem zero_sat (L : Nat) : Solvable template (callback (fun _ : Fin L => false)) := by
  rw [callback_sat]; simp [evenBits,scan_spec]

private theorem flip_unsat (j : Fin L) :
    ¬ Solvable template (callback (fun i => decide (i = j))) := by
  rw [callback_sat]
  have f : ((List.finRange L).filter (fun i => decide (i = j))).length = 1 := by
    have eqn (i : Fin L) : decide (i = j) = (i == j) := Bool.eq_iff_iff.mpr (by simp)
    simp only [eqn, ← List.count_eq_length_filter, List.count_finRange]
  simp [evenBits,scan_spec,f]

/-- For a correct adaptive bit reader, fixing the bits it saw on its
all-zero run fixes the answer on every input following that same run.
Every such certificate contains all L positions. -/
theorem must_read_all (seen : Finset (Fin L))
    (cert : ∀ x : Fin L → Bool, (∀ i ∈ seen, x i = false) → Solvable template (callback x)) :
    seen = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro j; by_contra miss
  apply flip_unsat j
  apply cert; intro i mem
  rw [decide_eq_false_iff_not]; exact fun e => miss (e ▸ mem)

/-- There is one variable, one listed row, and no template variation.
Even the number of input bit probes alone exceeds any proposed bound
based solely on these two cardinalities. -/
theorem no_callback_bit_bound (c e : Nat) :
    ∃ L : Nat, (∀ j : (callback (fun _ : Fin L => false)).Row, j ∈ [()]) ∧
      Solvable template (callback (fun _ : Fin L => false)) ∧
      ∀ seen : Finset (Fin L),
        (∀ x : Fin L → Bool, (∀ i ∈ seen, x i = false) → Solvable template (callback x)) →
        c*(1+1+1)^e < seen.card := by
  refine ⟨c*3^e+1,fun j => (List.mem_singleton.mpr (Subsingleton.elim (α := Unit) j ()) : (j : Unit) ∈ [()]),zero_sat _,fun seen cert => ?_⟩
  rw [must_read_all seen cert]; simp

end ZhukCSP.PolyInputLowerBound
