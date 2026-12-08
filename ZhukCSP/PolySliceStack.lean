import ZhukCSP.PolyBacksubCorrect

namespace ZhukCSP.PolyFieldTape

variable {p : Nat} [Fact p.Prime]

/-- All substitutions for a given prime, from a current parameter vector
back to the original chart. Other primes have separate stacks. -/
inductive Stack (p : Nat) [Fact p.Prime] : Nat → Nat → Type where
  | origin (k) : Stack p k k
  | cut (before : Stack p h k) (q : Plan p h) : Stack p q.family.dim k

def Stack.eval : Stack p h k → Tuple (ZMod p) h → Tuple (ZMod p) k
  | .origin _,x => x
  | .cut before q,x => before.eval (q.family.eval x)

def Stack.depth : Stack p h k → Nat
  | .origin _ => 0
  | .cut before _ => before.depth+1

/-- Each instruction consumes the materialized result of its successor.
The work already spent on that result is added once. -/
def Stack.run (alu : Arithmetic p) : Stack p h k → List (Digit p) → List (Digit p) × Nat
  | .origin _,xs => (xs,1)
  | .cut before q,xs =>
    let fresh := q.run alu xs
    let prev := before.run alu fresh.1
    (prev.1,fresh.2+prev.2+1)

theorem Stack.run_spec (s : Stack p h k) (xs : List (Digit p)) (x : Tuple (ZMod p) h)
    (hx : xs.map value = List.ofFn x) :
    ((s.run (arithmetic p) xs).1.map value) = List.ofFn (s.eval x) := by
  induction s generalizing xs with
  | origin => exact hx
  | cut before q ih => exact ih _ _ (q.run_spec xs x hx)

inductive Stack.Fits (B : Nat) : {h k : Nat} → Stack p h k → Prop where
  | origin (k) (bound : k ≤ B) : Fits B (.origin k)
  | cut {h k} {s : Stack p h k} {q : Plan p h} (prior : Fits B s) (bound : h ≤ B) : Fits B (.cut s q)

theorem Stack.run_bits (s : Stack p h k) (xs : List (Digit p)) (room : s.Fits B) :
    (s.run (arithmetic p) xs).2 ≤ 1+s.depth*((B+1)^2*(16*p+16)+1) := by
  induction room generalizing xs with
  | origin => simp [Stack.run,Stack.depth]
  | @cut h k prior q _ bound ih =>
    have step := q.run_bits xs
    have budget := Nat.mul_le_mul_right (16*p+16) (Nat.pow_le_pow_left (Nat.add_le_add_right bound 1) 2)
    have prev := ih (q.run (arithmetic p) xs).1
    change _+_+1 ≤ 1+(prior.depth+1)*_
    rw [Nat.succ_mul prior.depth]; omega

/-- A unary slot selector ends at its first zero. The field digit read from
the addressed cell is copied to the result tape. -/
def select (r : List (Digit p)) (slot : List Unit) : Digit p × Nat :=
  let ans := fetch (zeroDigit p) slot r
  let out := copy ans.1.val
  (⟨out.1,by dsimp only [out]; rw [copy_spec]; exact ans.1.property⟩,ans.2+out.2)

def Stack.coordinate (alu : Arithmetic p) (s : Stack p h k) (xs : List (Digit p)) (slot : List Unit) :=
  let r := s.run alu xs
  let out := select r.1 slot
  (out.1,r.2+out.2)

theorem Stack.coordinate_spec (s : Stack p h k) (xs : List (Digit p)) (x : Tuple (ZMod p) h)
    (hx : xs.map value = List.ofFn x) (slot : List Unit) (pos : slot.length < k) :
    value (s.coordinate (arithmetic p) xs slot).1 = s.eval x ⟨slot.length,pos⟩ ∧
    (s.coordinate (arithmetic p) xs slot).2 ≤ (s.run (arithmetic p) xs).2+2*(slot.length+1)+2*p := by
  let r := s.run (arithmetic p) xs
  have result := s.run_spec xs x hx
  have len : r.1.length = k := by simpa [r] using congrArg List.length result
  have good : slot.length < r.1.length := len.symm ▸ pos
  have read := fetch_get (zeroDigit p) slot r.1 good
  have ev : value r.1[slot.length] = s.eval x ⟨slot.length,pos⟩ := by
    change r.1.map value = _ at result
    have e := List.getElem_of_eq result (i := slot.length) (by simpa using good)
    rw [List.getElem_map,List.getElem_ofFn] at e
    exact e
  constructor
  · dsimp only [Stack.coordinate,select,value]
    change ((copy ↑(fetch (zeroDigit p) slot r.1).1).1.length : ZMod p) = _
    rw [read,copy_spec]; exact ev
  · dsimp only [Stack.coordinate,select]
    change r.2+((fetch _ slot r.1).2+(copy ↑(fetch _ slot r.1).1).2) ≤ _
    rw [read,copy_spec]; have := r.1[slot.length].property
    change r.2+((2*(slot.length+1))+2*(r.1[slot.length].val.length+1)) ≤ r.2+2*(slot.length+1)+2*p
    omega

end ZhukCSP.PolyFieldTape
