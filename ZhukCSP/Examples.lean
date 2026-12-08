import ZhukCSP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace ZhukCSP

def majority : Op Bool 3 := fun t => (t 0 && t 1) || (t 1 && t 2) || (t 0 && t 2)
def minority : Op Bool 3 := fun t => (t 0 ^^ t 1) ^^ t 2
def meet : Op Bool 2 := fun t => t 0 && t 1

/-- The binary positive clause, and the graph of Boolean parity. -/
def positiveClause : Rel Bool 2 := fun t => t 0 || t 1
def parity : Rel Bool 3 := fun t => (t 0 ^^ t 1) = t 2
def implication : Rel Bool 2 := fun t => t 0 = true → t 1 = true

theorem majority_laws : IsMajority majority := by unfold IsMajority; decide
theorem majority_wnu : IsWNU majority := by unfold IsWNU Idempotent; decide
theorem minority_malcev : IsMalcev minority := by unfold IsMalcev; decide
theorem minority_wnu : IsWNU minority := by unfold IsWNU Idempotent; decide
theorem meet_laws : IsSemilattice Bool.and := by unfold IsSemilattice; decide
theorem meet_wnu : IsWNU meet := by unfold IsWNU Idempotent; decide

theorem majority_clause : Preserves majority positiveClause := by
  unfold Preserves positiveClause majority
  decide

set_option maxRecDepth 4096 in
theorem minority_parity : Preserves minority parity := by
  unfold Preserves parity minority
  decide

theorem meet_implication : Preserves meet implication := by
  unfold Preserves implication meet
  decide

def oneInThree : Rel Bool 3 := fun t => (t 0).toNat + (t 1).toNat + (t 2).toNat = 1

/-- The three columns form a partition of the input rows. -/
private theorem partition_count {f : Op Bool k} (hf : Preserves f oneInThree)
    (a b c : Tuple Bool k) (h : ∀ i, (a i).toNat + (b i).toNat + (c i).toNat = 1) :
    (f a).toNat + (f b).toNat + (f c).toNat = 1 := by
  exact hf (fun i => ![a i, b i, c i]) h

def bits (s : Finset (Fin k)) : Tuple Bool k := fun i => decide (i ∈ s)

private theorem split_count {f : Op Bool k} (hf : Preserves f oneInThree)
    (s : Finset (Fin k)) (i : Fin k) (hi : i ∉ s) (hz : f (fun _ => false) = false) :
    (f (bits (insert i s))).toNat = (f (bits {i})).toNat + (f (bits s)).toNat := by
  let c := fun j => !(bits (insert i s) j)
  have h₁ := partition_count hf (bits {i}) (bits s) c (by
    intro j
    by_cases h : j = i
    · subst j; simp [bits, c, hi]
    · by_cases hj : j ∈ s <;> simp [bits, c, h, hj])
  have h₂ := partition_count hf (bits (insert i s)) (fun _ => false) c (by
    intro j; dsimp [c]; cases bits (insert i s) j <;> decide)
  rw [hz] at h₂
  change _ + 0 + _ = 1 at h₂
  omega

/-- No arity bound beyond non-unarity; preservation forces additive Boolean weights. -/
theorem oneInThree_no_wnu {k : Nat} (f : Op Bool k) :
    ¬ (Preserves f oneInThree ∧ IsWNU f) := by
  rintro ⟨hf, hk, hid, hw⟩
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hji : j ≠ i := by simp [i, j]
  have spike_eq (l : Fin k) : bits {l} = spike l false true := by
    funext a; by_cases h : a = l <;> simp [bits, spike, h]
  have each (l : Fin k) : f (bits {l}) = f (bits {i}) := by
    simpa only [spike_eq] using (hw false true l i)
  have hzero : f (bits {i}) = false := by
    have h := split_count hf {i} j (by simpa using hji) (hid false)
    rw [each j] at h
    cases he : f (bits {i})
    · rfl
    · rw [he] at h
      have bound : (f (bits (insert j {i}))).toNat ≤ 1 := by
        cases f (bits (insert j {i})) <;> decide
      change _ = 1 + 1 at h
      omega
  have vanish (s : Finset (Fin k)) : f (bits s) = false := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show bits (∅ : Finset (Fin k)) = (fun _ => false) from funext (by simp [bits])]
      exact hid false
    | insert l s hl ih =>
      have h := split_count hf s l hl (hid false)
      rw [each l, hzero, ih] at h
      cases he : f (bits (insert l s)) <;> simp_all
  have h := vanish Finset.univ
  rw [show bits (Finset.univ : Finset (Fin k)) = (fun _ => true) from funext (by simp [bits]), hid true] at h
  contradiction

theorem affine_malcev (A : Type) [AddCommGroup A] : IsMalcev (affine (A := A)) := by
  intro x y
  simp [affine]

def linearEquation (p : Nat) (c : Tuple (ZMod p) n) (d : ZMod p) : Rel (ZMod p) n :=
  fun t => ∑ j, c j * t j = d

theorem affine_linearEquation (p : Nat) (c : Tuple (ZMod p) n) (d : ZMod p) :
    Preserves affine (linearEquation p c d) := by
  intro x hx
  change ∑ j, c j * (x 0 j - x 1 j + x 2 j) = d
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hx 0, hx 1, hx 2, sub_self, zero_add]

theorem zmod_two_affine_wnu : IsWNU (affine (A := ZMod 2)) := by
  unfold IsWNU Idempotent spike affine
  decide

/-- A sign pattern names the unique falsifying tuple of a 3-SAT clause. -/
def threeSATClause (bad : Tuple Bool 3) : Rel Bool 3 := fun t => ∃ i, t i ≠ bad i

theorem threeSATClause_nontrivial (bad : Tuple Bool 3) :
    ¬ threeSATClause bad bad ∧ threeSATClause bad (fun i => !(bad i)) := by
  constructor
  · rintro ⟨i, hi⟩; exact hi rfl
  · exact ⟨0, by change (!(bad 0)) ≠ bad 0; cases bad 0 <;> decide⟩

end ZhukCSP
