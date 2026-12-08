import ZhukCSP.PolyInputDecisionTree
import ZhukCSP.HardnessVerifier
import ZhukCSP.WNUCore
import ZhukCSP.Examples

namespace ZhukCSP.AtomScopeLowerBound

open PolyInputLowerBound

abbrev signature : Signature := ⟨Unit, fun _ => 2⟩
def disequality : Template signature Bool := ⟨fun _ t => t 0 ≠ t 1⟩

theorem hasWNU : HasWNU disequality := by
  apply HasWNU.of_idempotent (w := majority) _ majority_wnu
  intro _
  change Preserves majority (fun t : Tuple Bool 2 => t 0 ≠ t 1)
  unfold Preserves majority
  decide

/-- The atom and its tag are present in the vector. Only evaluating the second
coordinate of its scope needs access to the bits. -/
def rows (x : Fin L → Bool) : Vector (Atom signature (Fin 2)) 1 :=
  #v[.rel () (fun i => if i = 0 then 0 else if evenBits x then 1 else 0)]

theorem rows_solvable (x : Fin L → Bool) :
    Solvable disequality (indexedInstance (rows x).get) ↔ evenBits x = true := by
  have spec (s : Fin 2 → Bool) :
      Solution disequality (indexedInstance (rows x).get) s ↔
        s 0 ≠ s (if evenBits x then 1 else 0) := by
    constructor
    · intro h
      exact h (0 : Fin 1)
    · intro h j
      fin_cases j
      exact h
  constructor
  · rintro ⟨s, hs⟩
    by_contra miss
    simpa [miss] using (spec s).mp hs
  · intro even
    refine ⟨fun i => decide (i = 1), (spec _).mpr ?_⟩
    rw [ite_eq_left even]
    decide

/-- Even if computation between bit probes is free, one relational atom on
two variables admits no uniform primitive cost bound in their counts when
the computation of its functional scope is included. -/
theorem every_reader_exceeds (c e : Nat) :
    ∃ L : Nat, ∀ reader : Reader L,
      (∀ x, reader.eval x = true ↔ Solvable disequality (indexedInstance (rows x).get)) →
      c * (2 + 1 + 1)^e < (reader.path (fun _ => false)).length := by
  obtain ⟨L, lower⟩ := PolyInputLowerBound.every_reader_exceeds (c * 4^e) 0
  refine ⟨L, fun reader correct => ?_⟩
  simpa only [Nat.pow_zero, Nat.mul_one] using lower reader
    (fun x => (correct x).trans ((rows_solvable x).trans (callback_sat x).symm))

/-- A necessary accounting property on the displayed inputs. Even an adaptive
machine with unlimited free computation must include its input probes in its cost. -/
def CountsScopeProbes (solve : ∀ {n m}, Vector (Atom signature (Fin n)) m → Bool × Nat) :=
  ∀ L, ∃ reader : Reader L, (∀ x, reader.eval x = (solve (rows x)).1) ∧
    ∀ x, (reader.path x).length ≤ (solve (rows x)).2

theorem no_primitive_bound :
    ¬ ∃ (c e : Nat) (solve : ∀ {n m}, Vector (Atom signature (Fin n)) m → Bool × Nat),
      CountsScopeProbes solve ∧ ∀ {n m} (input : Vector (Atom signature (Fin n)) m),
        ((solve input).1 = true ↔ Solvable disequality (indexedInstance input.get)) ∧
        (solve input).2 ≤ c * (n + m + 1)^e := by
  rintro ⟨c, e, solve, counts, spec⟩
  obtain ⟨L, lower⟩ := every_reader_exceeds c e
  obtain ⟨reader, result, probes⟩ := counts L
  have many := lower reader (fun x => by rw [result x]; exact (spec (rows x)).1)
  exact (Nat.not_lt_of_ge ((probes _).trans (spec _).2)) many

end ZhukCSP.AtomScopeLowerBound
