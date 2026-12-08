import ZhukCSP.PolyFieldTape

namespace ZhukCSP.PolyFieldTape

variable {p : Nat} [Fact p.Prime]

structure Arithmetic (p : Nat) where
  plus : ROM p
  times : ROM p
  minus : ROM p
  quotient : ROM p

def arithmetic (p : Nat) [Fact p.Prime] : Arithmetic p :=
  ⟨build (·+·),build (·*·),build (·-·),build (·/·)⟩

/-- Traverse the two rows together, including both end tests. Arithmetic
uses the field table tapes, so its cost depends on the actual digits. -/
def dot (alu : Arithmetic p) : List (Digit p) → List (Digit p) → Digit p × Nat
  | [], _ => (encode 0,1)
  | _::_, [] => (encode 0,2)
  | a::as, b::bs =>
    let v := applyROM alu.times a b
    let rest := dot alu as bs
    let out := applyROM alu.plus v.1 rest.1
    (out.1,2+v.2+rest.2+out.2)

def dotValue : List (ZMod p) → List (ZMod p) → ZMod p
  | [],_ | _::_,[] => 0
  | a::as,b::bs => a*b+dotValue as bs

theorem dot_spec (as bs : List (Digit p)) :
    value (dot (arithmetic p) as bs).1 = dotValue (as.map value) (bs.map value) := by
  induction as generalizing bs with
  | nil => simp [dot,dotValue,value_encode]
  | cons a as ih =>
    cases bs with
    | nil => simp [dot,dotValue,value_encode]
    | cons b bs =>
      simp only [dot,arithmetic,(applyROM_spec (p := p) (·+·) _ _).1,(applyROM_spec (p := p) (·*·) _ _).1,
        List.map_cons,dotValue]
      rw [← ih bs]; rfl

theorem dot_bits (as bs : List (Digit p)) :
    (dot (arithmetic p) as bs).2 ≤ (as.length+1)*(12*p+2) := by
  induction as generalizing bs with
  | nil => simp [dot]
  | cons a as ih =>
    cases bs with
    | nil => simp [dot]; nlinarith
    | cons b bs =>
      have mul := applyROM_bound (p := p) (·*·) a b
      have add := applyROM_bound (p := p) (·+·) (applyROM (build (·*·)) a b).1 (dot (arithmetic p) as bs).1
      have tail := ih bs
      change 2+_+_+_ ≤ (as.length+1+1)*(12*p+2)
      rw [Nat.succ_mul (as.length+1)]; dsimp only [arithmetic] at mul add tail ⊢; omega

theorem dot_ofFn (x y : Fin k → ZMod p) :
    dotValue (List.ofFn x) (List.ofFn y) = ∑ i, x i*y i := by
  induction k with
  | zero => simp [dotValue]
  | succ k ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ]
    exact congrArg (_+·) (ih _ _)

end ZhukCSP.PolyFieldTape
