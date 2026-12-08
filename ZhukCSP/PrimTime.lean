import Mathlib.Data.Fin.Basic

namespace ZhukCSP

/-- Execution on a unit-cost machine with bounded word addresses and stored arrays.
The second projection counts instructions. Binding only combines subexecutions. -/
structure Prim (α : Type u) where
  private mk ::
  result : α
  steps : Nat
  deriving Repr

namespace Prim

def ret (x : α) : Prim α := ⟨x, 0⟩

def seq (x : Prim α) (f : α → Prim β) : Prim β :=
  let y := f x.result
  ⟨y.result, x.steps + y.steps⟩

/-- Dependent bind. The equality is erased and the first execution is shared. -/
def seqEq (x : Prim α) (f : (a : α) → a = x.result → Prim β) : Prim β :=
  let y := f x.result rfl
  ⟨y.result, x.steps + y.steps⟩

instance : Monad Prim where
  pure := ret
  bind := seq

/-- The argument of a call is delayed until dispatch. -/
def call (f : Unit → Prim α) : Prim α :=
  let y := f ()
  ⟨y.result, 1 + y.steps⟩

def branch (b : Bool) (yes no : Unit → Prim α) : Prim α :=
  match b with
  | true => let y := yes (); ⟨y.result, 1 + y.steps⟩
  | false => let y := no (); ⟨y.result, 1 + y.steps⟩

def equal (a b : Fin n) : Prim Bool := ⟨a.val == b.val, 1⟩

/-- Address arithmetic. Executions using these instructions bound the operands
by their input dimensions and fixed template constants. -/
def add (x y : Nat) : Prim Nat := ⟨x + y, 1⟩
def mul (x y : Nat) : Prim Nat := ⟨x * y, 1⟩
def sub (x y : Nat) : Prim Nat := ⟨x - y, 1⟩
def modulo (x p : Nat) : Prim Nat := ⟨x % p, 1⟩

def negate (b : Bool) : Prim Bool := ⟨!b, 1⟩

/-- Transfer one bounded numeric operand. -/
def load (i : Fin n) : Prim (Fin n) := ⟨i, 1⟩

def cons (x : α) (xs : List α) : Prim (List α) := ⟨x :: xs, 1⟩

def read (v : Vector α n) (i : Fin n) : Prim α := ⟨v.get i, 1⟩

/-- Fetch an entry whose numeric address is itself a stored field. -/
def readOperand (v : Vector α n) (i : Fin n) : Prim α := seq (load i) (read v)

/-- The array header supplies the length, including when the type index is erased. -/
def length (v : Vector α n) : Prim {k : Nat // k = n} :=
  ⟨⟨v.toArray.size, v.size_toArray⟩, 1⟩

def emptyVec (α : Type u) : Prim (Vector α 0) := ⟨#v[], 1⟩

def push (v : Vector α n) (x : α) : Prim (Vector α (n+1)) := ⟨v.push x, 1⟩

def write (v : Vector α n) (i : Fin n) (x : α) : Prim (Vector α n) :=
  ⟨v.set i x, 1⟩

/-- Countdown with a delayed predecessor. Inspecting zero costs one instruction.
A successor uses a zero test and a decrement. The caller pays for each recursive call. -/
def down {ctx : Nat → Sort v} {out : Nat → Type u}
    (z : ctx 0 → Prim (out 0))
    (s : (k : Nat) → ctx (k+1) → (ctx k → Prim (out k)) → Prim (out (k+1))) :
    (k : Nat) → ctx k → Prim (out k)
  | 0, h => let y := z h; ⟨y.result, 1 + y.steps⟩
  | k+1, h =>
    let y := s k h (fun g => call fun _ => down z s k g)
    ⟨y.result, 1 + (1 + y.steps)⟩

/-- Inspect one list constructor. Recursion on the stored tail is delayed. -/
def listRec (z : Unit → Prim β) (s : α → (Unit → Prim β) → Prim β) : List α → Prim β
  | [] => let y := z (); ⟨y.result, 1 + y.steps⟩
  | x :: xs =>
    let y := s x (fun _ => call fun _ => listRec z s xs)
    ⟨y.result, 1 + y.steps⟩

/-- Read one constructor of an arbitrary stored tagged record before using its fields.
The unit result represents the tag read, the following pattern match selects the branch. -/
def tag : Prim Unit := ⟨(), 1⟩

/-- A scan visits indices in descending order and exits at its first failure.
The index limit can be obtained with `length` when it comes from a stored vector. -/
def allBelow (p : Fin n → Prim Bool) : (k : Nat) → k ≤ n → Prim Bool :=
  down (ctx := fun k => k ≤ n) (out := fun _ => Bool) (fun _ => ret true)
    (fun k h rest => seq (call fun _ => p ⟨k,h⟩) fun b =>
      branch b (fun _ => rest (Nat.le_of_succ_le h)) (fun _ => ret false))

def allVec (v : Vector α n) (p : α → Prim Bool) : Prim Bool :=
  seq (length v) fun size =>
    allBelow (fun i => seq (read v i) p) size.val (Nat.le_of_eq size.property)

private theorem allBelow_succ_result (p : Fin n → Prim Bool) (k) (h : k+1 ≤ n) :
    (allBelow p (k+1) h).1 =
      (if (p ⟨k,h⟩).1 then (allBelow p k (Nat.le_of_succ_le h)).1 else false) := by
  change (branch (p ⟨k,h⟩).1 _ _).1 = _
  cases (p ⟨k,h⟩).1 <;> rfl

private theorem allBelow_succ_steps (p : Fin n → Prim Bool) (k) (h : k+1 ≤ n) :
    (allBelow p (k+1) h).2 = 2 + ((1+(p ⟨k,h⟩).2) +
      (1+ if (p ⟨k,h⟩).1 then 1+(allBelow p k (Nat.le_of_succ_le h)).2 else 0)) := by
  change 1+(1+((1+(p ⟨k,h⟩).2)+(branch (p ⟨k,h⟩).1 _ _).2)) = _
  cases (p ⟨k,h⟩).1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    <;> exact (Nat.add_assoc 1 1 _).symm

theorem allBelow_spec (p : Fin n → Prim Bool) (k : Nat) (h : k ≤ n) :
    (allBelow p k h).1 = true ↔ ∀ i : Fin n, i.val < k → (p i).1 = true := by
  induction k with
  | zero => simp [allBelow, down, ret]
  | succ k ih =>
    rw [allBelow_succ_result]
    cases hb : (p ⟨k,h⟩).1 with
    | false =>
      simp only [Bool.false_eq_true, ite_false, false_iff]
      intro good
      exact Bool.noConfusion (hb.symm.trans (good ⟨k,h⟩ (Nat.lt_succ_self _)))
    | true =>
      simp only [ite_true, ih]
      constructor
      · intro good i hi
        by_cases e : i.val = k
        · have eqi : i = ⟨k,h⟩ := Fin.ext e
          simpa only [eqi] using hb
        · exact good i (by omega)
      · exact fun good i hi => good i (Nat.lt_succ_of_lt hi)

theorem allBelow_cost (p : Fin n → Prim Bool) (k : Nat) (h : k ≤ n) (B : Nat)
    (bound : ∀ i, (p i).2 ≤ B) :
    (allBelow p k h).2 ≤ 1 + k * (B + 5) := by
  induction k with
  | zero => simp [allBelow, down, ret]
  | succ k ih =>
    have rest := ih (Nat.le_of_succ_le h)
    have here := bound ⟨k,h⟩
    rw [allBelow_succ_steps, Nat.succ_mul]
    cases (p ⟨k,h⟩).1 <;> simp <;> omega

@[simp] theorem allVec_spec (v : Vector α n) (p : α → Prim Bool) :
    (allVec v p).1 = true ↔ ∀ i : Fin n, (p (v.get i)).1 = true := by
  change (allBelow (fun i => seq (read v i) p) _ _).1 = true ↔ _
  rw [allBelow_spec]
  simp only [length, v.size_toArray, seq, read]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

theorem allVec_cost (v : Vector α n) (p : α → Prim Bool) (B : Nat) (hb : ∀ x, (p x).2 ≤ B) :
    (allVec v p).2 ≤ 2 + n * (B + 6) := by
  have q := allBelow_cost (fun i => seq (read v i) p) n (Nat.le_refl n)
    (1+B) (fun i => Nat.add_le_add_left (hb (v.get i)) 1)
  change 1 + (allBelow (fun i => seq (read v i) p) v.toArray.size _).steps ≤ _
  simp only [v.size_toArray]
  rw [show 1+B+5 = B+6 by omega] at q
  omega

/-- List membership with a counted comparison subroutine. The constructor read,
predicate dispatch, Boolean test and tail dispatch are all in the execution. -/
def anyList (p : α → Prim Bool) : List α → Prim Bool :=
  listRec (fun _ => ret false) fun x rest =>
    seq (call fun _ => p x) fun b => branch b (fun _ => ret true) rest

private theorem anyList_cons_result (p : α → Prim Bool) (x : α) (xs : List α) :
    (anyList p (x :: xs)).1 = (if (p x).1 then true else (anyList p xs).1) := by
  change (branch (p x).1 _ _).1 = _
  cases (p x).1 <;> rfl

private theorem anyList_cons_steps (p : α → Prim Bool) (x : α) (xs : List α) :
    (anyList p (x :: xs)).2 =
      1 + ((1+(p x).2) + (1+ if (p x).1 then 0 else 1+(anyList p xs).2)) := by
  change 1+((1+(p x).2)+(branch (p x).1 _ _).2) = _
  cases (p x).1 <;> rfl

theorem anyList_spec (p : α → Prim Bool) (xs : List α) :
    (anyList p xs).1 = true ↔ ∃ x ∈ xs, (p x).1 = true := by
  induction xs with
  | nil => simp [anyList, listRec, ret]
  | cons x xs ih =>
    rw [anyList_cons_result]
    cases hb : (p x).1 <;> simp [ih, hb]

theorem anyList_cost (p : α → Prim Bool) (xs : List α) (B : Nat) (hb : ∀ x, (p x).2 ≤ B) :
    (anyList p xs).2 ≤ 1 + xs.length * (B + 4) := by
  induction xs with
  | nil => simp [anyList, listRec, ret]
  | cons x xs ih =>
    have here := hb x
    rw [anyList_cons_steps, List.length_cons, Nat.succ_mul]
    cases (p x).1 <;> simp <;> omega

end Prim
end ZhukCSP
