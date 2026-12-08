import ZhukCSP.PrimVector

namespace ZhukCSP.Prim

def both (first : Prim Bool) (second : Unit → Prim Bool) : Prim Bool :=
  seq first fun b => branch b second (fun _ => ret false)

def whenTrue (first : Prim Bool) (second : Unit → Prim Bool) : Prim Bool :=
  seq first fun b => branch b second (fun _ => ret true)

@[simp] theorem both_spec (x : Prim Bool) (y : Unit → Prim Bool) :
    (both x y).1 = true ↔ x.1 = true ∧ (y ()).1 = true := by
  rcases x with ⟨b,c⟩
  cases b <;> simp [both, seq, branch, ret]

@[simp] theorem whenTrue_spec (x : Prim Bool) (y : Unit → Prim Bool) :
    (whenTrue x y).1 = true ↔ (x.1 = true → (y ()).1 = true) := by
  rcases x with ⟨b,c⟩
  cases b <;> simp [whenTrue, seq, branch, ret]

theorem both_cost (x : Prim Bool) (y : Unit → Prim Bool) :
    (both x y).2 ≤ x.2 + 1 + (y ()).2 := by
  rcases x with ⟨b,c⟩
  cases b <;> simp [both, seq, branch, ret, Nat.add_assoc]

theorem whenTrue_cost (x : Prim Bool) (y : Unit → Prim Bool) :
    (whenTrue x y).2 ≤ x.2 + 1 + (y ()).2 := by
  rcases x with ⟨b,c⟩
  cases b <;> simp [whenTrue, seq, branch, ret, Nat.add_assoc]

@[simp] theorem equal_spec (x y : Fin n) : (equal x y).1 = true ↔ x = y := by simp [equal, Fin.ext_iff]

def every (n : Nat) (p : Fin n → Prim Bool) := allBelow p n (Nat.le_refl _)

@[simp] theorem every_spec (p : Fin n → Prim Bool) :
    (every n p).1 = true ↔ ∀ i, (p i).1 = true := by simp [every, allBelow_spec]

theorem every_cost (p : Fin n → Prim Bool) (B) (hb : ∀ i, (p i).2 ≤ B) :
    (every n p).2 ≤ 1 + n*(B+5) := allBelow_cost p n (Nat.le_refl _) B hb

def someIndex (n : Nat) (p : Fin n → Prim Bool) : Prim Bool := do
  let allFalse ← every n (fun i => seq (p i) negate)
  negate allFalse

@[simp] theorem someIndex_spec (p : Fin n → Prim Bool) :
    (someIndex n p).1 = true ↔ ∃ i, (p i).1 = true := by
  change (! (every n _).1) = true ↔ _
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, every_spec]
  simp [seq, negate]

theorem someIndex_cost (p : Fin n → Prim Bool) (B) (hb : ∀ i, (p i).2 ≤ B) :
    (someIndex n p).2 ≤ 2+n*(B+6) := by
  have h := every_cost (fun i => seq (p i) negate) (B+1) (fun i => Nat.add_le_add_right (hb i) 1)
  rw [show B+1+5 = B+6 by omega] at h
  change (every n (fun i => seq (p i) negate)).steps + 1 ≤ _
  omega

/-- Execute the transformer exactly `k` times, charging control and dispatch. -/
def iterate (f : α → Prim α) (k : Nat) (x : α) : Prim α :=
  down (ctx := fun _ => α) (out := fun _ => α) ret
    (fun _ y prev => seq (call fun _ => f y) prev) k x

theorem iterate_step (f : α → Prim α) (k) (x) : (iterate f (k+1) x).1 = (iterate f k (f x).1).1 := rfl

theorem iterate_cost (f : α → Prim α) (k) (x) (B) (hb : ∀ x, (f x).2 ≤ B) :
    (iterate f k x).2 ≤ 1+k*(B+4) := by
  induction k generalizing x with
  | zero => simp [iterate, down, ret]
  | succ k ih =>
    have h := ih (f x).1
    have cur := hb x
    change 1+(1+((1+(f x).steps)+(1+(iterate f k (f x).1).steps))) ≤ _
    rw [Nat.succ_mul]
    omega

/-- Traverse a physical list, allocating each output cons cell. -/
def mapList (f : α → Prim β) : List α → Prim (List β) :=
  listRec (fun _ => ret []) fun x rest => do
    let y ← call fun _ => f x
    let ys ← rest ()
    cons y ys

theorem mapList_result (f : α → Prim β) (xs : List α) :
    (mapList f xs).1 = xs.map (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons (f x).1) ih

theorem mapList_cost (f : α → Prim β) (xs : List α) (B) (hb : ∀ x, (f x).2 ≤ B) :
    (mapList f xs).2 ≤ 1+xs.length*(B+4) := by
  induction xs with
  | nil => simp [mapList, listRec, ret]
  | cons x xs ih =>
    have cur := hb x
    change 1+((1+(f x).steps) + ((1+(mapList f xs).steps)+1)) ≤ _
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Call each test until it returns a value, retaining the prescribed scan order. -/
def firstSome (f : α → Prim (Option β)) : List α → Prim (Option β) :=
  listRec (fun _ => ret none) fun a next => do
    let answer ← call fun _ => f a
    let _ ← tag
    match answer with
    | some x => ret (some x)
    | none => next ()

theorem firstSome_value (f : α → Prim (Option β)) (xs : List α) :
    (firstSome f xs).1 = xs.findSome? (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (match (f x).1 with | some y => ret (some y) | none => call (fun _ => firstSome f xs)).1 = _
    cases h : (f x).1 with
    | none => simpa only [List.findSome?,h,call] using ih
    | some y => simp [List.findSome?,h,ret]

theorem firstSome_cost (f : α → Prim (Option β)) (xs : List α) (B) (hb : ∀ x, (f x).2 ≤ B) :
    (firstSome f xs).2 ≤ 1+xs.length*(B+4) := by
  induction xs with
  | nil => simp [firstSome,listRec,ret]
  | cons x xs ih =>
    have cur := hb x
    change 1+((1+(f x).steps)+(1+(match (f x).1 with
       | some y => ret (some y) | none => call (fun _ => firstSome f xs)).steps)) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    cases (f x).1 <;> simp only [ret,call] <;> omega

end ZhukCSP.Prim
