import ZhukCSP.PolyTapeProduct

namespace ZhukCSP.PolyFieldTape

open Gaussian PolyGaussian
variable {p : Nat} [Fact p.Prime]

structure Pivot (p n : Nat) where
  first : Digit p
  tail : List (Digit p)
  length : tail.length = n
  rhs : Digit p

def Pivot.row (r : Pivot p n) : Row (ZMod p) (n+1) :=
  ⟨Vector.ofFn (Fin.cons (value r.first) (fun i => value (r.tail.get ⟨i.val,by rw [r.length]; exact i.isLt⟩))),value r.rhs⟩

inductive Plan (p : Nat) : Nat → Type where
  | done : Plan p 0
  | free : Plan p n → Plan p (n+1)
  | pivot : Pivot p n → Plan p n → Plan p (n+1)

def Plan.family : Plan p n → Family (ZMod p) n
  | .done => ⟨0,id⟩
  | .free old => freeHead old.family
  | .pivot r old => forcedHead r.row old.family

def zeroDigit (p : Nat) [Fact p.Prime] : Digit p := encode 0

/-- Follow the free/pivot instructions once. A pivot reads its already
computed tail in order and exposes that same tail to the previous row. -/
def Plan.run (alu : Arithmetic p) : Plan p n → List (Digit p) → List (Digit p) × Nat
  | .done,_ => ([],1)
  | .free old,xs =>
    let rest := old.run alu xs.tail
    let v := xs.headD (zeroDigit p)
    let c := copy v.val
    (⟨c.1,by dsimp [c]; rw [copy_spec]; exact v.property⟩ :: rest.1,rest.2+c.2+3)
  | .pivot r old,xs =>
    let rest := old.run alu xs
    let acc := dot alu r.tail rest.1
    let diff := applyROM alu.minus r.rhs acc.1
    let out := applyROM alu.quotient diff.1 r.first
    (out.1::rest.1,rest.2+acc.2+diff.2+out.2+2)

theorem Plan.run_bits (q : Plan p n) (xs : List (Digit p)) :
    (q.run (arithmetic p) xs).2 ≤ (n+1)^2*(16*p+16) := by
  induction q generalizing xs with
  | done => simp [Plan.run]
  | @free n old ih =>
    have bound := ih xs.tail
    let v := xs.headD (zeroDigit p)
    have sz := v.property
    change _+ (copy v.val).2+3 ≤ _
    rw [copy_spec]; simp only
    rw [show (n+1+1)^2 = (n+1)^2+(2*n+3) by ring,add_mul]
    nlinarith
  | @pivot n r old ih =>
    let rest := old.run (arithmetic p) xs
    let acc := dot (arithmetic p) r.tail rest.1
    let diff := applyROM (build (·-·)) r.rhs acc.1
    have h := ih xs
    have a := dot_bits r.tail rest.1
    rw [r.length] at a
    have b := applyROM_bound (·-·) r.rhs acc.1
    have c := applyROM_bound (·/·) diff.1 r.first
    change rest.2+acc.2+diff.2+(applyROM (build (·/·)) diff.1 r.first).2+2 ≤ _
    change rest.2 ≤ _ at h
    change acc.2 ≤ _ at a
    change diff.2 ≤ _ at b
    rw [show (n+1+1)^2 = (n+1)^2+(2*n+3) by ring,add_mul]
    nlinarith

end ZhukCSP.PolyFieldTape
