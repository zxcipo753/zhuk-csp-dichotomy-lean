import ZhukCSP.PrimLoops
import ZhukCSP.Gaussian
import Mathlib.Data.ZMod.Basic

namespace ZhukCSP.StoredGaussian
open Gaussian Prim

/-- Positive modulus allows coefficients to use their physical `Fin` representation. -/
abbrev Scalar (p : Nat) := ZMod (p+1)
abbrev ROM (p : Nat) := Vector (Vector (Fin (p+1)) (p+1)) (p+1)

structure FieldBook (p : Nat) where
  plus : ROM p
  minus : ROM p
  times : ROM p
  quotient : ROM p

def lookup (t : ROM p) (x y : Fin (p+1)) := Prim.seq (Prim.read t x) fun r => Prim.read r y

def FieldBook.Exact [Fact (p+1).Prime] (F : FieldBook p) :=
  (∀ x y : Scalar p, (lookup F.plus x y).1 = x+y) ∧
  (∀ x y : Scalar p, (lookup F.minus x y).1 = x-y) ∧
  (∀ x y : Scalar p, (lookup F.times x y).1 = x*y) ∧
  (∀ x y : Scalar p, (lookup F.quotient x y).1 = x/y)

def rom (p : Nat) (op : Scalar p → Scalar p → Scalar p) : ROM p :=
  Vector.ofFn fun x => Vector.ofFn (op x)

def fieldBook (p : Nat) [Fact (p+1).Prime] : FieldBook p :=
  ⟨rom p (·+·), rom p (·-·), rom p (·*·), rom p (·/·)⟩

private theorem get_fn (f : Fin k → α) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp

theorem fieldBook_exact (p : Nat) [Fact (p+1).Prime] : (fieldBook p).Exact := by
  have ok (op : Scalar p → Scalar p → Scalar p) (x y : Fin (p+1)) :
      (lookup (rom p op) x y).1 = op x y := by
    change (((Vector.ofFn (fun j : Fin (p+1) => Vector.ofFn (op j))).get x).get y) = _
    erw [get_fn, get_fn]
  exact ⟨ok _,ok _,ok _,ok _⟩

def nextIndex (i : Fin n) : Prim (Fin (n+1)) :=
  Prim.seqEq (Prim.add i.val 1) fun j e => Prim.ret ⟨j, e ▸ Nat.succ_lt_succ i.isLt⟩

def tailEntry (r : Row (Scalar p) (n+1)) (i : Fin n) := Prim.seq (nextIndex i) (Prim.read r.coeff)

def tailRow (r : Row (Scalar p) (n+1)) : Prim (Row (Scalar p) n) := do
  let c ← Prim.tabulate n (tailEntry r)
  let b ← Prim.load r.rhs
  return ⟨c,b⟩

def cross (F : FieldBook p) (a x b y : Fin (p+1)) : Prim (Fin (p+1)) := do
  let u ← lookup F.times a x
  let v ← lookup F.times b y
  lookup F.minus u v

def reduceRow (F : FieldBook p) (q r : Row (Scalar p) (n+1)) : Prim (Row (Scalar p) n) := do
  let a ← Prim.read q.coeff 0
  let b ← Prim.read r.coeff 0
  let c ← Prim.tabulate n fun j => do
    let i ← nextIndex j
    let x ← Prim.read r.coeff i
    let y ← Prim.read q.coeff i
    cross F a x b y
  let x ← Prim.load r.rhs
  let y ← Prim.load q.rhs
  let z ← cross F a x b y
  return ⟨c,z⟩

private theorem row_ext {r s : Row K n} (coeff : ∀ i, r.coeff.get i = s.coeff.get i) (rhs : r.rhs = s.rhs) :
    r = s := by
  have he : r.coeff = s.coeff := Vector.ext (fun i hi => coeff ⟨i,hi⟩)
  cases r; cases s; congr

theorem tailRow_value [Fact (p+1).Prime] (r : Row (Scalar p) (n+1)) : (tailRow r).1 = r.tail := by
  refine row_ext (fun i => ?_) rfl
  exact (Prim.tabulate_get _ i).trans (get_fn (fun j : Fin n => r.coeff.get j.succ) i).symm

theorem cross_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact) (a x b y : Scalar p) :
    (cross F a x b y).1 = a*x-b*y := by
  exact (ok.2.1 _ _).trans (congrArg₂ (·-·) (ok.2.2.1 a x) (ok.2.2.1 b y))

theorem reduceRow_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact) (q r : Row (Scalar p) (n+1)) :
    (reduceRow F q r).1 = eliminate q r := by
  refine row_ext (fun i => ?_) (cross_value ok ..)
  exact (Prim.tabulate_get _ i).trans ((cross_value ok ..).trans (get_fn (fun j : Fin n => q.head*r.coeff.get j.succ-r.head*q.coeff.get j.succ) i).symm)

theorem tailRow_cost (r : Row (Scalar p) (n+1)) : (tailRow r).2 ≤ 3+n*7 := by
  have h := Prim.tabulate_cost (tailEntry r) 2 (fun _ => Nat.le_refl 2)
  change (Prim.tabulate n (tailEntry r)).steps+(1+0) ≤ _
  omega

theorem reduceRow_cost (F : FieldBook p) (q r : Row (Scalar p) (n+1)) :
    (reduceRow F q r).2 ≤ 12+n*14 := by
  let entry (j : Fin n) := do
    let i ← nextIndex j
    let x ← Prim.read r.coeff i
    let y ← Prim.read q.coeff i
    cross F (q.coeff.get 0) x (r.coeff.get 0) y
  have h := Prim.tabulate_cost entry 9 (fun _ => Nat.le_refl 9)
  change 1+(1+((Prim.tabulate n entry).steps+(1+(1+(6+0))))) ≤ _
  omega

/-- Read pivot candidates in order and stop at the first nonzero head. -/
def findPivot : List (Row (Scalar p) (n+1)) → Prim (Option (Row (Scalar p) (n+1))) :=
  Prim.listRec (fun _ => Prim.ret none) fun r rest => do
    let x ← Prim.read r.coeff 0
    let z ← Prim.equal x 0
    Prim.branch z rest (fun _ => Prim.ret (some r))

private theorem findPivot_cons (r : Row (Scalar p) (n+1)) (rs : List (Row (Scalar p) (n+1))) :
    (findPivot (r :: rs)).1 =
      (if (Prim.equal (r.coeff.get 0) 0).1 then (findPivot rs).1 else some r) := by
  change (Prim.branch (Prim.equal (r.coeff.get 0) 0).1 _ _).1 = _
  cases (Prim.equal (r.coeff.get 0) 0).1 <;> rfl

theorem findPivot_value [Fact (p+1).Prime] (rs : List (Row (Scalar p) (n+1))) :
    (findPivot rs).1 = pivot rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [findPivot_cons]
    by_cases h : r.head = 0
    · erw [ite_eq_left ((Prim.equal_spec _ _).mpr h), ih]
      simp [pivot, h]
    · erw [ite_eq_right (fun z => h ((Prim.equal_spec _ _).mp z))]
      simp [pivot, h]

theorem findPivot_cost (rs : List (Row (Scalar p) (n+1))) : (findPivot rs).2 ≤ 1+rs.length*5 := by
  induction rs with
  | nil => exact Nat.le_refl 1
  | cons r rs ih =>
    change 1+(1+(1+(Prim.branch (Prim.equal (r.coeff.get 0) 0).1 _ _).steps)) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    cases (Prim.equal (r.coeff.get 0) 0).1
    · change 1+(1+(1+(1+0))) ≤ _; omega
    · change 1+(1+(1+(1+(1+(findPivot rs).steps)))) ≤ _; omega

def lower (F : FieldBook p) (q : Option (Row (Scalar p) (n+1))) (rs : List (Row (Scalar p) (n+1))) := do
  let _ ← Prim.tag
  match q with
  | none => Prim.mapList tailRow rs
  | some r => Prim.mapList (reduceRow F r) rs

theorem lower_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (q : Option (Row (Scalar p) (n+1))) (rs : List (Row (Scalar p) (n+1))) :
    (lower F q rs).1 = descend q rs := by
  cases q with
  | none => exact (Prim.mapList_result _ _).trans (List.map_congr_left (fun x _ => tailRow_value x))
  | some r => exact (Prim.mapList_result _ _).trans (List.map_congr_left (fun x _ => reduceRow_value ok r x))

theorem lower_cost (F : FieldBook p) (q : Option (Row (Scalar p) (n+1))) (rs : List (Row (Scalar p) (n+1))) :
    (lower F q rs).2 ≤ 2+rs.length*(16+n*14) := by
  have cap (f : Row (Scalar p) (n+1) → Prim (Row (Scalar p) n)) (hb : ∀ r, (f r).2 ≤ 12+n*14) :
      1+(Prim.mapList f rs).steps ≤ 2+rs.length*(16+n*14) := by
    have h := Prim.mapList_cost f rs _ hb
    rw [show 12+n*14+4 = 16+n*14 by omega] at h
    omega
  cases q with
  | none => exact cap _ (fun r => (tailRow_cost r).trans (by omega))
  | some r => exact cap _ (reduceRow_cost F r)

end ZhukCSP.StoredGaussian
