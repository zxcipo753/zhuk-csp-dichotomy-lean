import ZhukCSP.PolyDigitIO

namespace ZhukCSP.PolyFieldTape

open Gaussian PolyGaussian
variable {p : Nat} [Fact p.Prime]

/-- A block that received no equation keeps one free instruction per
column. The count records each tag read and instruction write. -/
def freePlan (p : Nat) : (n : Nat) → Plan p n × Nat
  | 0 => (.done,1)
  | n+1 => let rest := freePlan p n; (.free rest.1,rest.2+2)

omit [Fact p.Prime] in
theorem freePlan_bits (n : Nat) : (freePlan p n).2 = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [freePlan,ih]; omega

theorem assemble_empty (n : Nat) : assemble (p := p) n [] = some (freePlan p n).1 := by
  induction n with
  | zero => rfl
  | succ n ih => change (assemble n []).map Plan.free = _; rw [ih]; rfl

private theorem assemble_zero (n : Nat) (r : Row (ZMod p) n) (c : ∀ i, r.coeff.get i = 0) (h : r.rhs = 0) :
    assemble n [r] = some (freePlan p n).1 := by
  induction n with
  | zero => simp [assemble,h,freePlan]
  | succ n ih =>
    have head : r.head = 0 := c 0
    have pivotEq : pivot [r] = none := by simp [pivot,head]
    rw [assemble,pivotEq]
    change (assemble n [r.tail]).map Plan.free = _
    rw [ih r.tail (fun i => by simp [Row.tail,Vector.get]; exact c i.succ) h]; rfl

private theorem cancelled (r : Row (ZMod p) (n+1)) :
    assemble n (descend (some r) [r]) = some (freePlan p n).1 := by
  apply assemble_zero
  · intro i; simp [eliminate,Vector.get]
  · simp [eliminate]

/-- A learned cut has at most one row in a prime block. After the first
nonzero pivot its only residual row vanishes, so no elimination table
has to be built. The stored suffix is shared by the pivot descriptor. -/
def digitSlice (rhs : Digit p) : (n : Nat) → (xs : List (Digit p)) → xs.length = n → Option (Plan p n) × Nat
  | 0,_,_ => (if rhs.val.isEmpty then some .done else none,2)
  | n+1,[],h => False.elim (by simp at h)
  | n+1,a::as,h =>
    have length : as.length = n := Nat.succ.inj h
    if a.val.isEmpty then
      let rest := digitSlice rhs n as length
      (rest.1.map .free,rest.2+4)
    else
      let rest := freePlan p n
      (some (.pivot ⟨a,as,length,rhs⟩ rest.1),rest.2+5)

omit [Fact p.Prime] in
theorem digitSlice_bits (rhs : Digit p) (n : Nat) (xs : List (Digit p)) (h : xs.length = n) :
    (digitSlice rhs n xs h).2 ≤ 5*n+2 := by
  induction n generalizing xs with
  | zero => simp [digitSlice]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      rw [digitSlice]; split
      · have := ih xs (Nat.succ.inj h); dsimp only; omega
      · dsimp only; rw [freePlan_bits]; omega

private theorem empty_digit (v : ZMod p) : (encode v).val.isEmpty = true ↔ v = 0 := by
  simp [encode,ZMod.val_eq_zero]

theorem digitSlice_ok (rhs : ZMod p) (n : Nat) (r : Row (ZMod p) n) (h : rhs = r.rhs) :
    let xs := List.ofFn (fun i => encode (r.coeff.get i))
    (digitSlice (encode rhs) n xs (List.length_ofFn)).1 = assemble n [r] := by
  induction n with
  | zero =>
    simp only [digitSlice,assemble,List.all_cons,List.all_nil,Bool.and_true,empty_digit,h]
    split <;> simp_all
  | succ n ih =>
    let a := encode r.head
    let tail := List.ofFn (fun i : Fin n => encode (r.coeff.get i.succ))
    have xs : List.ofFn (fun i => encode (r.coeff.get i)) = a::tail := List.ofFn_succ
    have rest : List.ofFn (fun i => encode (r.tail.coeff.get i)) = tail := by
      apply congrArg List.ofFn; funext i; simp [Row.tail,Vector.get]; rfl
    simp only
    rw [show (digitSlice (encode rhs) (n+1) _ _).1 =
      (digitSlice (encode rhs) (n+1) (a::tail) (by simp [tail])).1 from by congr 2]
    rw [digitSlice,assemble]
    by_cases head : r.head = 0
    · have z : a.val.isEmpty = true := (empty_digit r.head).mpr head
      have pivotEq : pivot [r] = none := by simp [pivot,head]
      simp only [z,ite_true,pivotEq,descend,List.map_cons,List.map_nil]
      apply congrArg (Option.map Plan.free)
      simpa only [rest] using ih r.tail h
    · have z : ¬ a.val.isEmpty = true := fun e => head ((empty_digit _).mp e)
      have pivotEq : pivot [r] = some r := by simp [pivot,head]
      simp only [z,Bool.false_eq_true,ite_false,pivotEq,cancelled,Option.map_some,pivotOf,a,tail,h]

end ZhukCSP.PolyFieldTape
