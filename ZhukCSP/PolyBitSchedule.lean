import ZhukCSP.PolyCallPolynomial
import ZhukCSP.PolyCyclePolynomial

namespace ZhukCSP.PolyMeter

/-- A finite rectangular loop schedule. A word access charges address
arithmetic, the address and payload, and a read and a write. The width
parameter bounds variable indices, table sizes and coordinate counts. -/
inductive Schedule where
  | cells | word | one
  | seq (a b : Schedule)
  | nested (a b : Schedule)
deriving DecidableEq

namespace Schedule

instance : Add Schedule := ⟨.seq⟩
instance : Mul Schedule := ⟨.nested⟩

def bits (W : Nat) : Schedule → Nat
  | .cells => W
  | .word => 256*(1+Nat.log2 W)
  | .one => 1
  | .seq a b => a.bits W+b.bits W
  | .nested a b => a.bits W*b.bits W

def degree : Schedule → Nat
  | .one => 0
  | .cells | .word => 1
  | .seq a b => max a.degree b.degree
  | .nested a b => a.degree+b.degree

def factor : Schedule → Nat
  | .one | .cells => 1
  | .word => 512
  | .seq a b => a.factor+b.factor
  | .nested a b => a.factor*b.factor

theorem polynomial (s : Schedule) (pos : 1 ≤ W) : s.bits W ≤ s.factor*W^s.degree := by
  induction s with
  | cells | one => simp [bits,factor,degree]
  | word => simp only [bits,factor,degree,pow_one]; have := Nat.log2_le_self W; omega
  | seq a b ia ib =>
    simp only [bits,factor,degree,add_mul]
    exact Nat.add_le_add (ia.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_max_left ..))))
      (ib.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_max_right ..))))
  | nested a b ia ib =>
    simp only [bits,factor,degree,pow_add]
    exact (Nat.mul_le_mul ia ib).trans_eq (by ring)

end Schedule

/-- Each primitive operates on finite tables in a common frame. Scans
below use a rectangular extent W, which includes the fixed local row and
operation tables. One word covers binary indices and fixed-field values. -/
inductive Kernel where
  | setup | chart | graph | projection | catalog | crucial | deletion | probes | components | slice
deriving DecidableEq

namespace Kernel

/-- Nest an instruction under independent finite scans, with W entries each. -/
private def scans : Nat → Schedule → Schedule
  | 0,body => body
  | n+1,body => .cells * scans n body

private def io := Schedule.word
/-- Stored tuples, their scope and the current domain list. -/
private def row := scans 3 io
/-- Flood passes, source and target, constraints and their two columns. -/
private def flood := scans 6 row
/-- Label grouping, fibre and catalog lookup, and indexed scalar reads. -/
private def address := scans 5 io
/-- Pivot scans, dense elimination, back substitution and vector access. -/
private def gauss := scans 4 io
/-- Previous slices, their blocks and parameter-vector entries. Each
slice buffers its complete vector before calling its predecessor. -/
private def coordinate := address + scans 3 (gauss+address)
private def pin := scans 2 (coordinate+row)
/-- A two-index axis table, its linear lookup and scalar comparisons. -/
private def axes := scans 4 (scans 1 io+pin)

def schedule : Kernel → Schedule
  | .setup => scans 1 (row+address)
  | .chart => scans 1 (scans 1 row+gauss) + gauss
  | .graph => scans 2 (flood+scans 1 row)
  | .projection => scans 4 row
  | .catalog => scans 1 (address+row)
  | .crucial => scans 2 (scans 1 (scans 1 row+address)+scans 2 (pin+row)) + scans 2 row
  | .deletion => scans 2 row + address + scans 1 (pin+row)
  | .probes => scans 1 (pin+row)
  | .components => scans 4 (flood+pin+axes) + scans 5 coordinate
  | .slice => scans 1 (gauss+scans 1 coordinate)

/-- Price of reading a parameterized scalar at the requested address. -/
def coordinatePrice (W : Nat) := coordinate.bits W

theorem coordinate_word (h : 1 ≤ W) : Schedule.word.bits W ≤ coordinatePrice W := by
  have nested : ∀ n, Schedule.word.bits W ≤ (scans n io).bits W := by
    intro n; induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact ih.trans (Nat.le_mul_of_pos_left _ h)
  exact (nested 5).trans (Nat.le_add_right ..)

theorem component_coordinate_budget (W : Nat) :
    W^5*coordinatePrice W ≤ components.schedule.bits W := by
  change _ ≤ _ + W*(W*(W*(W*(W*coordinatePrice W))))
  rw [← show W^5*coordinatePrice W = W*(W*(W*(W*(W*coordinatePrice W)))) by ring]
  exact Nat.le_add_left _ _

def weight := 65536

theorem all_degrees (op : Kernel) : op.schedule.degree ≤ 24 ∧ op.schedule.factor ≤ weight := by
  cases op <;> decide

theorem deletion_bounds : deletion.schedule.degree ≤ 20 ∧ deletion.schedule.factor ≤ 8192 := by decide

theorem price_bound (op : Kernel) (positive : 1 ≤ W) : op.schedule.bits W ≤ weight*W^24 :=
  (op.schedule.polynomial positive).trans (Nat.mul_le_mul (all_degrees op).2
    (Nat.pow_le_pow_right positive (all_degrees op).1))

end Kernel

/-- Scope powersets and closure tests enumerate only fixed-template tuples.
The arity of the template operation affects this coefficient alone. -/
def tableScale (C : PolyPreprocess.Catalog d) (k : Nat) :=
  let rows := (d+2)^(k+2)
  let tables := scopeTables d k
  (scale d k+1)*(d+k+C.excessArity+C.cuts.length+C.charts.length+rows+
    tables^2+rows^(C.excessArity+2)+4)

def extent (C : PolyPreprocess.Catalog d) (k n m : Nat) := tableScale C k*(n+m+1)

theorem extent_pos (C : PolyPreprocess.Catalog d) (k n m : Nat) : 1 ≤ extent C k n m := by
  unfold extent tableScale
  exact Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_succ _) (by omega)) (Nat.zero_lt_succ _)

end ZhukCSP.PolyMeter
