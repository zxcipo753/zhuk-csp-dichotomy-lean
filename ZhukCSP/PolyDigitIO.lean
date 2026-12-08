import ZhukCSP.PolySliceStack

namespace ZhukCSP.PolyFieldTape

def doubleMarks : List Unit → List Unit × Nat
  | [] => ([],2)
  | _::xs => let r := doubleMarks xs; (()::()::r.1,r.2+3)

theorem doubleMarks_spec (xs : List Unit) :
    (doubleMarks xs).1.length = 2*xs.length ∧ (doubleMarks xs).2 = 3*xs.length+2 := by
  induction xs with
  | nil => decide
  | cons a xs ih => simp [doubleMarks,ih.1,ih.2]; omega

/-- Read one binary digit and advance to its tail. Duplicate the suffix's
unary marks; the low bit determines whether one extra mark is emitted. -/
def marks (n : Nat) : List Unit × Nat :=
  if h : n = 0 then ([],2) else
    let tail := marks (n/2)
    let both := doubleMarks tail.1
    if n%2 = 0 then (both.1,tail.2+both.2+3)
    else (()::both.1,tail.2+both.2+4)
termination_by n
decreasing_by omega

theorem marks_spec (n : Nat) : (marks n).1.length = n ∧ (marks n).2 ≤ 12*n+2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [marks]; split
    next z => subst n; decide
    next ne =>
      have tail := ih (n/2) (by omega)
      have both := doubleMarks_spec (marks (n/2)).1
      dsimp only; split <;> simp only [List.length_cons] <;> omega

variable {p : Nat} [Fact p.Prime]

def storeDigit (x : ZMod p) : Digit p × Nat :=
  let r := marks x.val
  (⟨r.1,(marks_spec _).1 ▸ x.val_lt⟩,r.2)

theorem storeDigit_ok (x : ZMod p) : value (storeDigit x).1 = x := by
  simp [storeDigit,value,(marks_spec _).1]

theorem storeDigit_bits (x : ZMod p) : (storeDigit x).2 ≤ 12*p+2 :=
  (marks_spec x.val).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 12 x.val_lt.le) _)

def storeInput (x : Tuple (ZMod p) n) : List (Fin n) → List (Digit p) × Nat
  | [] => ([],1)
  | i::is => let v := storeDigit (x i); let r := storeInput x is; (v.1::r.1,v.2+r.2+3)

theorem storeInput_ok (x : Tuple (ZMod p) n) (is : List (Fin n)) :
    (storeInput x is).1.map value = is.map x := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [storeInput,storeDigit_ok,ih]

theorem storeInput_bits (x : Tuple (ZMod p) n) (is : List (Fin n)) :
    (storeInput x is).2 ≤ is.length*(12*p+5)+1 := by
  induction is with
  | nil => simp [storeInput]
  | cons i is ih =>
    simp only [storeInput,List.length_cons,Nat.succ_mul is.length]
    have := storeDigit_bits (x i); omega

/-- The decoder tape is constant for this prime and contains all packed
field digits in increasing order. -/
def decoder (p : Nat) : List (ZMod p) := List.ofFn (fun j : Fin p => (j.val : ZMod p))

def loadDigit (book : List (ZMod p)) (x : Digit p) := fetch 0 x.val book

theorem loadDigit_spec (x : Digit p) :
    loadDigit (decoder p) x = (value x,2*(x.val.length+1)) := by
  have inside : x.val.length < (decoder p).length := by simpa [decoder] using x.property
  rw [loadDigit,fetch_get _ _ _ inside]; simp [decoder,value]

def Stack.read (alu : Arithmetic p) (book : List (ZMod p)) (s : Stack p h k) (x : Tuple (ZMod p) h) (i : Fin k) :=
  let input := storeInput x (List.finRange h)
  let slot := marks i.val
  let r := s.coordinate alu input.1 slot.1
  let out := loadDigit book r.1
  (out.1,input.2+slot.2+r.2+out.2)

theorem Stack.read_ok (s : Stack p h k) (x : Tuple (ZMod p) h) (i : Fin k) :
    (s.read (arithmetic p) (decoder p) x i).1 = s.eval x i := by
  let xs := storeInput x (List.finRange h)
  have hx : xs.1.map value = List.ofFn x := by rw [storeInput_ok,List.ofFn_eq_map]
  have len := (marks_spec i.val).1
  have slot : (marks i.val).1.length < k := by rw [len]; exact i.isLt
  unfold Stack.read; simp only [loadDigit_spec]
  exact (s.coordinate_spec xs.1 x hx _ slot).1.trans (congrArg (s.eval x) (Fin.ext len))

theorem Stack.read_bits (s : Stack p h k) (x : Tuple (ZMod p) h) (i : Fin k)
    (fit : s.Fits B) (dh : h ≤ B) (dk : k ≤ B) (ds : s.depth ≤ B) (dp : p ≤ B) :
    (s.read (arithmetic p) (decoder p) x i).2 ≤ 128*(B+1)^4 := by
  let xs := storeInput x (List.finRange h)
  let slot := marks i.val
  have hx : xs.1.map value = List.ofFn x := by rw [storeInput_ok,List.ofFn_eq_map]
  have hslot : slot.1.length = i.val := (marks_spec _).1
  have cap : slot.1.length < k := by rw [hslot]; exact i.isLt
  have rc := (s.coordinate_spec xs.1 x hx slot.1 cap).2
  have stack := s.run_bits xs.1 fit
  have input := storeInput_bits x (List.finRange h)
  rw [List.length_finRange] at input
  let r := s.coordinate (arithmetic p) xs.1 slot.1
  have out := r.1.property
  have number := (marks_spec i.val).2
  change xs.2 ≤ _ at input
  change r.2 ≤ _ at rc
  change slot.2 ≤ _ at number
  change xs.2+slot.2+r.2+(loadDigit (decoder p) r.1).2 ≤ _
  rw [loadDigit_spec]
  have pa : s.depth*((B+1)^2*(16*p+16)+1) ≤ B*((B+1)^2*(16*B+16)+1) := by gcongr
  have pb : h*(12*p+5) ≤ B*(12*B+5) := by gcongr
  have idx := i.isLt
  nlinarith only [out,rc,stack,number,input,hslot,pa,pb,idx,dk,dp,Nat.zero_le B]

end ZhukCSP.PolyFieldTape
