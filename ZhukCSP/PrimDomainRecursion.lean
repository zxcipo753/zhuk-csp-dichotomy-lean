import ZhukCSP.PrimDomainDriver
import ZhukCSP.PolyFixedFuel

namespace ZhukCSP.Stored

open Search PolyPreprocess PolySolve PolyIrreducibility

/-- Inspect the zero tag of a bounded address. -/
def zeroWord (v : Nat) : Prim Bool :=
  Prim.seq Prim.tag fun _ => match v with | 0 => Prim.ret true | _+1 => Prim.ret false

theorem zeroWord_spec (v : Nat) : (zeroWord v).1 = true ↔ v = 0 := by cases v <;> simp [zeroWord,Prim.seq,Prim.tag,Prim.ret]

theorem zeroWord_cost (v : Nat) : (zeroWord v).2 = 1 := by cases v <;> rfl

/-- Inspect at most one more list cell than the fixed template bound. -/
def shortList (limit : Nat) (xs : List α) : Prim Bool :=
  Prim.down (ctx := fun _ => List α) (out := fun _ => Bool)
    (fun ys => Prim.seq Prim.tag fun _ => match ys with | [] => Prim.ret true | _::_ => Prim.ret false)
    (fun _ ys rest => Prim.seq Prim.tag fun _ => match ys with | [] => Prim.ret true | _::zs => rest zs) limit xs

theorem shortList_spec (limit : Nat) (xs : List α) : (shortList limit xs).1 = true ↔ xs.length ≤ limit := by
  induction limit generalizing xs with
  | zero => cases xs <;> simp [shortList,Prim.down,Prim.seq,Prim.tag,Prim.ret]
  | succ j ih =>
    cases xs with
    | nil => exact ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
    | cons x xs => exact (ih xs).trans (Nat.succ_le_succ_iff).symm

theorem shortList_cost (limit : Nat) (xs : List α) : (shortList limit xs).2 ≤ 2+limit*4 := by
  induction limit generalizing xs with
  | zero => cases xs <;> exact Nat.le_refl 2
  | succ j ih =>
    cases xs with
    | nil => change 3 ≤ 2+(j+1)*4; omega
    | cons x xs => have h := ih xs; change 1+(1+(1+(1+(shortList j xs).steps))) ≤ _; omega

def shapeCheck (k r : Nat) (qs : Vector (Constraint n d) m) : Prim Bool :=
  Prim.allVec qs fun q => do
    let ar ← Prim.length q.scope
    let excess ← Prim.sub ar.val k
    Prim.both (zeroWord excess) fun _ => shortList r q.tuples

theorem shapeCheck_spec (qs : Vector (Constraint n d) m) : (shapeCheck k r qs).1 = true ↔ Bounded qs k r := by
  rw [shapeCheck,Prim.allVec_spec]
  change (∀ i, (Prim.both (zeroWord ((qs.get i).scope.toArray.size-k)) _).1 = true) ↔ _
  simp only [Prim.both_spec,zeroWord_spec,Nat.sub_eq_zero_iff_le,Vector.size_toArray,shortList_spec,Bounded]

theorem shapeCheck_cost (qs : Vector (Constraint n d) m) :
    (shapeCheck k r qs).2 ≤ 2+m*(6+r*4+6) := by
  apply Prim.allVec_cost
  intro q
  have h := Prim.both_cost (zeroWord (q.scope.toArray.size-k)) (fun _ => shortList r q.tuples)
  rw [zeroWord_cost] at h
  have tail := shortList_cost r q.tuples
  change 1+(1+(Prim.both (zeroWord (q.scope.toArray.size-k)) (fun _ => shortList r q.tuples)).steps) ≤ _
  omega

def inhabitedBoard (D : Board n d Bool) : Prim Bool :=
  Prim.every n fun v => Prim.someIndex d fun a => atCell D (v,a)

theorem inhabitedBoard_value (D : Board n d Bool) :
    (inhabitedBoard D).1 = emptyInput (domainSet D) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inhabitedBoard,Prim.every_spec,Prim.someIndex_spec,emptyInput,decide_eq_true_iff,domain_mem]

theorem inhabitedBoard_cost (D : Board n d Bool) : (inhabitedBoard D).2 ≤ 1+n*(2+d*8+5) :=
  Prim.every_cost _ _ (fun _ => Prim.someIndex_cost _ 2 (fun _ => Nat.le_refl 2))

/-- A strict reduction revisits the same network with its new domain. The
residual routine is called precisely when the nonlinear round requests it. -/
def domainLoop (round : X → Prim (DomainResult X)) (residual : X → Prim (Bool ⊕ X))
    (fuel : Nat) (start : X) : Prim Bool :=
  Prim.down (ctx := fun _ => X) (out := fun _ => Bool) (fun _ => Prim.ret false)
    (fun _ D rest => do
      let s ← Prim.call fun _ => round D
      let _ ← Prim.tag
      match s with
      | .answer b => Prim.ret b
      | .reduce E => rest E
      | .linear => do
        let result ← Prim.call fun _ => residual D
        let _ ← Prim.tag
        match result with
        | .inl b => Prim.ret b
        | .inr E => rest E) fuel start

def referenceLoop (round : X → DomainResult X) (residual : X → Bool ⊕ X) : Nat → X → Bool
  | 0, _ => false
  | fuel+1, D => match round D with
    | .answer b => b
    | .reduce E => referenceLoop round residual fuel E
    | .linear => match residual D with
      | .inl b => b
      | .inr E => referenceLoop round residual fuel E

def DomainResult.map (f : X → Y) : DomainResult X → DomainResult Y
  | .answer b => .answer b
  | .reduce x => .reduce (f x)
  | .linear => .linear

theorem domainLoop_value (interpret : X → Y) (round : X → Prim (DomainResult X)) (residual : X → Prim (Bool ⊕ X))
    (step : Y → DomainResult Y) (finish : Y → Bool ⊕ Y)
    (hr : ∀ x, (round x).1.map interpret = step (interpret x))
    (hl : ∀ x, (residual x).1.map id interpret = finish (interpret x)) (fuel) (x : X) :
    (domainLoop round residual fuel x).1 = referenceLoop step finish fuel (interpret x) := by
  induction fuel generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [referenceLoop,← hr x]
    change (match (round x).1 with
      | .answer b => Prim.ret b
      | .reduce y => Prim.call (fun _ => domainLoop round residual j y)
      | .linear => _).result = _
    cases (round x).1 with
    | answer => rfl
    | reduce y => exact ih y
    | linear =>
      simp only [DomainResult.map,← hl x]
      change (match (residual x).1 with
        | .inl b => Prim.ret b | .inr y => Prim.call (fun _ => domainLoop round residual j y)).result = _
      cases (residual x).1 with
      | inl => rfl
      | inr y => exact ih y

theorem domainLoop_cost (round : X → Prim (DomainResult X)) (residual : X → Prim (Bool ⊕ X))
    (hr : ∀ x, (round x).2 ≤ R) (hl : ∀ x, (residual x).2 ≤ L) (fuel) (x : X) :
    (domainLoop round residual fuel x).2 ≤ 1+fuel*(R+L+7) := by
  induction fuel generalizing x with
  | zero => simp [domainLoop,Prim.down,Prim.ret]
  | succ j ih =>
    have cr := hr x
    have cl := hl x
    rw [Nat.succ_mul]
    change 1+(1+((1+(round x).steps)+(1+(match (round x).1 with
      | .answer b => Prim.ret b | .reduce y => Prim.call (fun _ => domainLoop round residual j y)
      | .linear => _).steps))) ≤ _
    cases (round x).1 with
    | answer b => change 1+(1+((1+_)+(1+0))) ≤ _; omega
    | reduce y => have tail := ih y; change 1+(1+((1+_)+(1+(1+(domainLoop round residual j y).steps)))) ≤ _; omega
    | linear =>
      change 1+(1+((1+_)+(1+((1+(residual x).steps)+(1+(match (residual x).1 with
        | .inl b => Prim.ret b | .inr y => Prim.call (fun _ => domainLoop round residual j y)).steps))))) ≤ _
      cases (residual x).1 with
      | inl => change 1+(1+((1+_)+(1+((1+_)+(1+0))))) ≤ _; omega
      | inr y => have tail := ih y; change 1+(1+((1+_)+(1+((1+_)+(1+(1+(domainLoop round residual j y).steps)))))) ≤ _; omega

end ZhukCSP.Stored
