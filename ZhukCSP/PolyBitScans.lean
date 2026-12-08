import ZhukCSP.PolyFrameSize

namespace ZhukCSP.PolyBitScans

/-- Compare two least-significant-digit-first binary words. Reading the
two digits, comparing them and taking the branch cost four operations.
The equal case advances both heads. -/
def compareBits : Nat → Nat → Nat → Bool × Nat
  | 0,_,_ => (true,1)
  | k+1,x,y =>
    if x%2 = y%2 then
      let r := compareBits k (x/2) (y/2)
      (r.1,r.2+6)
    else (false,4)

theorem compareBits_ok (h x y : Nat) (hx : x < 2^h) (hy : y < 2^h) :
    (compareBits h x y).1 = true ↔ x = y := by
  induction h generalizing x y with
  | zero => simp only [pow_zero] at hx hy; simp [compareBits,show x = y by omega]
  | succ k ih =>
    rw [pow_succ] at hx hy; unfold compareBits; split
    next e => rw [ih _ _ (by omega) (by omega)]; omega
    next e => simp; exact fun h => e (h ▸ rfl)

theorem compareBits_bound (h x y : Nat) : (compareBits h x y).2 ≤ 6*h+1 := by
  induction h generalizing x y with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    unfold compareBits; split <;> simp only
    · have := ih (x/2) (y/2); omega
    · omega

def indexEq (x y : Fin n) := compareBits (n.log2+1) x.val y.val

theorem indexEq_ok (x y : Fin n) : (indexEq x y).1 = true ↔ x = y :=
  (compareBits_ok _ _ _ (x.isLt.trans Nat.lt_log2_self) (y.isLt.trans Nat.lt_log2_self)).trans Fin.val_inj

theorem indexEq_bits (x y : Fin n) : (indexEq x y).2 ≤ 6*(n.log2+1)+1 := compareBits_bound ..

/-- Disjunction and the sum of the operations executed so far. -/
@[ext] structure Hits where
  found : Bool
  bits : Nat

instance : Zero Hits := ⟨⟨false,0⟩⟩
instance : Add Hits := ⟨fun a b => ⟨a.found || b.found,a.bits+b.bits⟩⟩

instance : AddCommMonoid Hits where
  nsmul := nsmulRec
  add_assoc a b c := by ext; exact Bool.or_assoc ..; exact Nat.add_assoc ..
  add_comm a b := by ext; exact Bool.or_comm ..; exact Nat.add_comm ..
  zero_add a := by ext; exact Bool.false_or _; exact Nat.zero_add _
  add_zero a := by ext; exact Bool.or_false _; exact Nat.add_zero _

/-- Scan the finite table once. Each entry incurs a record tag test and an
OR gate, followed by a terminal tag test. -/
def any (D : Finset A) (f : A → Bool × Nat) : Bool × Nat :=
  let r := ∑ a ∈ D, (⟨(f a).1,(f a).2+2⟩ : Hits)
  (r.found,r.bits+1)

private theorem sum_found (D : Finset A) (f : A → Hits) :
    (∑ a ∈ D, f a).found = true ↔ ∃ a ∈ D, (f a).found = true := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    rw [Finset.sum_insert fresh]
    change (f a).found || (∑ z ∈ s, f z).found = true ↔ _
    simp [ih]

private theorem sum_bits (D : Finset A) (f : A → Hits) :
    (∑ a ∈ D, f a).bits = ∑ a ∈ D, (f a).bits := by
  classical
  induction D using Finset.induction_on with
  | empty => rfl
  | @insert a s fresh ih =>
    simp only [Finset.sum_insert fresh]; change _+_ = _+_; rw [ih]

theorem any_ok (D : Finset A) (f : A → Bool × Nat) :
    (any D f).1 = true ↔ ∃ a ∈ D, (f a).1 = true := sum_found .. 

theorem any_bits (D : Finset A) (f : A → Bool × Nat) (h : ∀ a ∈ D, (f a).2 ≤ B) :
    (any D f).2 ≤ D.card*(B+2)+1 := by
  unfold any; simp only [sum_bits]
  have le := Finset.sum_le_sum (fun a ha => Nat.add_le_add_right (h a ha) 2)
  simpa using Nat.add_le_add_right le 1

def all (D : Finset A) (f : A → Bool × Nat) :=
  let miss := any D fun a => let z := f a; (!z.1,z.2+1)
  (!miss.1,miss.2+1)

theorem all_ok (D : Finset A) (f : A → Bool × Nat) :
    (all D f).1 = true ↔ ∀ a ∈ D, (f a).1 = true := by
  simp [all,← Bool.not_eq_true,any_ok]

theorem all_bits (D : Finset A) (f : A → Bool × Nat) (h : ∀ a ∈ D, (f a).2 ≤ B) :
    (all D f).2 ≤ D.card*(B+1+2)+1+1 :=
  Nat.add_le_add_right (any_bits D _ (fun a ha => Nat.add_le_add_right (h a ha) 1)) 1

end ZhukCSP.PolyBitScans
