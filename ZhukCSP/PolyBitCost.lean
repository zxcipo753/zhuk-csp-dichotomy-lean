import ZhukCSP.PolyAffineSystems

namespace ZhukCSP.PolyBitCost

open Gaussian

/-- Fixed-width binary addresses. The address space includes two rectangular
matrix buffers, a saved pivot row, and the template field-operation tables. -/
def addressBits (p n r : Nat) := 1 + Nat.log2 (4*(r+1)*(n+1) + 4*(p+1)^2 + 1)
def valueBits (p : Nat) := 1 + Nat.log2 p

structure Prices where
  address : Nat
  value : Nat

/-- A cell transfer consumes an address and the bits of the cell. The extra
address word allows incrementing a cursor, and two control bits record the
operation and loop test. A prime-field operation is a lookup in a fixed
binary table with a two-operand key. -/
def Prices.transfer (c : Prices) := 2*c.address+c.value+2
def Prices.field (c : Prices) := 3*c.transfer+2*c.value+2
def Prices.test (c : Prices) := c.transfer+c.value+1

/-- Two pivot coefficients are read, two products and a subtraction are
evaluated, and the new coefficient is written to the output row. The cost
covers both ordinary coefficients and right hand sides. -/
def Prices.cell (c : Prices) := 5*c.transfer+3*c.field
def Prices.unit (c : Prices) := c.cell+c.test+c.transfer+1

/-- Forward elimination for a decision query. The trace counts the actual
pivot scan, then copies or eliminates every surviving dense coefficient.
The last scan stops at the first inconsistent constant. -/
def machine [Field K] [DecidableEq K] (c : Prices) :
    (n : Nat) → List (Row K n) → Bool × Nat
  | 0, rs =>
    let scan := measuredFind (fun r => decide (r.rhs ≠ 0)) rs
    (scan.1.isNone,scan.2*c.test + 1)
  | n+1, rs =>
    let scan := measuredFind (fun r => decide (r.head ≠ 0)) rs
    let next := machine c n (descend scan.1 rs)
    let charge := if scan.1.isSome then c.cell else 2*c.transfer
    (next.1,scan.2*c.test + rs.length*(n+1)*charge + next.2 + 1)

theorem machine_correct [Field K] [DecidableEq K] (c : Prices) (n) (rs : List (Row K n)) :
    (machine c n rs).1 = true ↔ ∃ x, Satisfies rs x := by
  suffices same : (machine c n rs).1 = (solve n rs).isSome by rw [same,solve_isSome_iff]
  induction n with
  | zero =>
    simp only [machine,(measuredFind_spec _ rs).1,solve]
    split
    next all =>
      have no : rs.find? (fun r => decide (r.rhs ≠ 0)) = none := by
        apply List.find?_eq_none.mpr
        intro r hr; simp [of_decide_eq_true (List.all_eq_true.mp all r hr)]
      rw [no]; rfl
    next bad =>
      have ne : rs.find? (fun r => decide (r.rhs ≠ 0)) ≠ none := by
        intro e; apply bad; apply List.all_eq_true.mpr
        intro r hr; simpa using List.find?_eq_none.mp e r hr
      cases e : rs.find? (fun r => decide (r.rhs ≠ 0)) with
      | none => exact (ne e).elim
      | some _ => rfl
  | succ n ih =>
    simp only [machine,(measuredFind_spec _ rs).1,solve,pivot,Option.isSome_map]
    exact ih _

theorem machine_bound [Field K] [DecidableEq K] (c : Prices) (n) (rs : List (Row K n)) :
    (machine c n rs).2 ≤ (rs.length+1)*(n+1)^2*c.unit := by
  have test : c.test ≤ c.unit := by simp [Prices.unit]; omega
  have pos : 0 < c.unit := Nat.zero_lt_succ _
  induction n with
  | zero =>
    have h := (measuredFind_spec (fun r : Row K 0 => decide (r.rhs ≠ 0)) rs).2
    simp only [machine,Nat.zero_add,one_pow,Nat.mul_one]
    exact (Nat.add_le_add (Nat.mul_le_mul h test) pos).trans_eq (Nat.succ_mul ..).symm
  | succ n ih =>
    let scan := measuredFind (fun r : Row K (n+1) => decide (r.head ≠ 0)) rs
    have count : scan.2 ≤ rs.length := (measuredFind_spec _ _).2
    have smaller :=  ih (descend scan.1 rs)
    have len : (descend scan.1 rs).length = rs.length := by cases scan.1 <;> simp [descend]
    rw [len] at smaller
    have charge : (if scan.1.isSome then c.cell else 2*c.transfer) ≤ c.unit := by
      split <;> simp [Prices.unit,Prices.cell] <;> omega
    change scan.2*c.test + rs.length*(n+1)*_ + _ + 1 ≤ _
    calc
      _ ≤ rs.length*c.unit + rs.length*(n+1)*c.unit + (rs.length+1)*(n+1)^2*c.unit + c.unit :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul count test)
          (Nat.mul_le_mul_left _ charge)) smaller) pos
      _ ≤ _ := by ring_nf; omega

def dense (p : Nat) [Fact p.Prime] (n) (rs : List (Row (ZMod p) n)) :=
  machine ⟨addressBits p n rs.length,valueBits p⟩ n rs

theorem dense_bit_complexity (p : Nat) [Fact p.Prime] (n) (rs : List (Row (ZMod p) n)) :
    ((dense p n rs).1 = true ↔ ∃ x, Satisfies rs x) ∧
    (dense p n rs).2 ≤ 2048*(p+1)^2*(n+rs.length+1)^5 := by
  refine ⟨machine_correct ..,(machine_bound ..).trans ?_⟩
  let r := rs.length
  have a := Nat.log2_le_self (4*(r+1)*(n+1)+4*(p+1)^2+1)
  have v := Nat.log2_le_self p
  let c : Prices := ⟨addressBits p n r,valueBits p⟩
  change (r+1)*(n+1)^2*c.unit ≤ 2048*(p+1)^2*(n+r+1)^5
  have u : c.unit ≤ 2048*(p+1)^2*(n+r+1)^2 := by
    dsimp [c,Prices.unit,Prices.cell,Prices.field,Prices.test,Prices.transfer,addressBits,valueBits]
    nlinarith only [a,v,Nat.zero_le n,Nat.zero_le r,Nat.zero_le p,
      Nat.zero_le (n*r),Nat.zero_le (p*n),Nat.zero_le (p*r)]
  calc
    _ ≤ ((n+r+1)*(n+r+1)^2)*(2048*(p+1)^2*(n+r+1)^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)) u
    _ = _ := by ring

end ZhukCSP.PolyBitCost
