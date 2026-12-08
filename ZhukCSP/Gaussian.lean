import ZhukCSP.Affine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ZhukCSP.Gaussian

variable {K : Type} [Field K]

structure Row (K : Type) (n : Nat) where
  coeff : Vector K n
  rhs : K

def Row.dot (r : Row K n) (x : Tuple K n) : K := ∑ i, r.coeff.get i * x i

def Satisfies (rs : List (Row K n)) (x : Tuple K n) := ∀ r ∈ rs, r.dot x = r.rhs

def Row.tail (r : Row K (n+1)) : Row K n := ⟨Vector.ofFn (fun i => r.coeff.get i.succ),r.rhs⟩
def Row.head (r : Row K (n+1)) := r.coeff.get 0

omit [Field K] in
private theorem get_ofFn (f : Fin n → K) (i : Fin n) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

theorem dot_cons (r : Row K (n+1)) (a : K) (x : Tuple K n) :
    r.dot (Fin.cons a x) = r.head*a + r.tail.dot x := by
  simp only [Row.dot,Fin.sum_univ_succ,Row.head,Row.tail,Fin.cons_zero,Fin.cons_succ,get_ofFn]

/-- Fraction-free elimination of the first coefficient. Each output row is materialized. -/
def eliminate (p r : Row K (n+1)) : Row K n :=
  ⟨Vector.ofFn (fun i => p.head*r.coeff.get i.succ - r.head*p.coeff.get i.succ),
   p.head*r.rhs - r.head*p.rhs⟩

theorem eliminate_dot (p r : Row K (n+1)) (x : Tuple K n) :
    (eliminate p r).dot x = p.head*r.tail.dot x - r.head*p.tail.dot x := by
  simp only [Row.dot,eliminate,Row.tail,get_ofFn,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum]

private theorem eliminate_iff (p r : Row K (n+1)) (hp : p.head ≠ 0) (a : K) (x : Tuple K n)
    (h : p.dot (Fin.cons a x) = p.rhs) :
    (eliminate p r).dot x = (eliminate p r).rhs ↔ r.dot (Fin.cons a x) = r.rhs := by
  rw [dot_cons] at h
  rw [eliminate_dot,dot_cons]
  change _ = p.head*r.rhs - r.head*p.rhs ↔ _
  constructor
  · intro e
    apply mul_left_cancel₀ hp
    linear_combination e + r.head * h
  · intro e
    linear_combination p.head * e - r.head * h

def pivot [DecidableEq K] (rs : List (Row K (n+1))) := rs.find? (fun r => decide (r.head ≠ 0))

def descend (p : Option (Row K (n+1))) (rs : List (Row K (n+1))) : List (Row K n) :=
  match p with
  | none => rs.map Row.tail
  | some q => rs.map (eliminate q)

def extend (p : Option (Row K (n+1))) (x : Tuple K n) : Tuple K (n+1) :=
  let a := match p with
    | none => 0
    | some q => (q.rhs - q.tail.dot x) / q.head
  Fin.cons a x

private theorem tail_iff [DecidableEq K] (rs : List (Row K (n+1))) (x : Tuple K n) :
    Satisfies (descend (pivot rs) rs) x ↔ ∃ a, Satisfies rs (Fin.cons a x) := by
  cases e : pivot rs with
  | none =>
    have hz (r) (hr : r ∈ rs) : r.head = 0 := by simpa using List.find?_eq_none.mp e r hr
    simp only [descend,Satisfies,List.forall_mem_map,dot_cons]
    exact ⟨fun h => ⟨0,fun r hr => by simpa [Row.tail] using h r hr⟩,
      fun ⟨a,h⟩ r hr => by simpa [hz r hr,Row.tail] using h r hr⟩
  | some p =>
    have hp : p.head ≠ 0 := of_decide_eq_true (List.find?_some (p := fun r : Row K (n+1) => decide (r.head ≠ 0)) e)
    have m := List.mem_of_find?_eq_some e
    let a := (p.rhs-p.tail.dot x)/p.head
    have ha : p.dot (Fin.cons a x) = p.rhs := by rw [dot_cons]; dsimp [a]; field_simp; ring
    simp only [descend,Satisfies,List.forall_mem_map]
    exact ⟨fun h => ⟨a,fun r hr => (eliminate_iff p r hp a x ha).mp (h r hr)⟩,
      fun ⟨b,h⟩ r hr => (eliminate_iff p r hp b x (h p m)).mpr (h r hr)⟩

theorem extend_solution [DecidableEq K] (rs : List (Row K (n+1))) {x : Tuple K n}
    (h : Satisfies (descend (pivot rs) rs) x) : Satisfies rs (extend (pivot rs) x) := by
  obtain ⟨a,ha⟩ := (tail_iff rs x).mp h
  cases e : pivot rs with
  | none =>
    intro r hr
    have hz : r.head = 0 := by simpa using List.find?_eq_none.mp e r hr
    simpa [extend,dot_cons,hz] using ha r hr
  | some p =>
    have hp : p.head ≠ 0 := of_decide_eq_true (List.find?_some (p := fun r : Row K (n+1) => decide (r.head ≠ 0)) e)
    have he := ha p (List.mem_of_find?_eq_some e)
    rw [dot_cons] at he
    have eqn : (p.rhs-p.tail.dot x)/p.head = a := by
      apply (div_eq_iff hp).mpr; linear_combination -he
    simpa [extend,eqn] using ha

/-- The empty-column case tests the residual constants. Free variables are set to zero. -/
def solve [DecidableEq K] : (n : Nat) → List (Row K n) → Option (Tuple K n)
  | 0, rs => if rs.all (fun r => decide (r.rhs = 0)) then some Fin.elim0 else none
  | n+1, rs =>
    let p := pivot rs
    (solve n (descend p rs)).map (extend p)

theorem solve_spec [DecidableEq K] (n : Nat) (rs : List (Row K n)) :
    match solve n rs with
    | some x => Satisfies rs x
    | none => ¬ ∃ x, Satisfies rs x := by
  induction n with
  | zero =>
    by_cases h : (rs.all (fun r => decide (r.rhs = 0))) = true
    · rw [solve,ite_eq_left h]
      intro r hr; simp only [Row.dot,Finset.univ_eq_empty,Finset.sum_empty]
      exact (of_decide_eq_true (List.all_eq_true.mp h r hr)).symm
    · rw [solve,ite_eq_right h]
      rintro ⟨x,hx⟩
      apply h; apply List.all_eq_true.mpr; intro r hr
      simp only [decide_eq_true_eq]; simpa [Row.dot] using (hx r hr).symm
  | succ n ih =>
    have ihs := ih (descend (pivot rs) rs)
    rw [solve]
    cases he : solve n (descend (pivot rs) rs) with
    | some x => rw [he] at ihs; exact extend_solution rs ihs
    | none =>
      rw [he] at ihs
      rintro ⟨x,hx⟩
      apply ihs; refine ⟨Fin.tail x,(tail_iff rs _).mpr ⟨x 0,?_⟩⟩
      simpa using hx

theorem solve_isSome_iff [DecidableEq K] (rs : List (Row K n)) :
    (solve n rs).isSome = true ↔ ∃ x, Satisfies rs x := by
  have h := solve_spec n rs
  cases he : solve n rs with
  | none => rw [he] at h; simp [h]
  | some x => rw [he] at h; simp [show ∃ x, Satisfies rs x from ⟨x,h⟩]

theorem solution_coset (rs : List (Row K n)) {a : Tuple K n} (ha : Satisfies rs a)
    (x : Tuple K n) : Satisfies rs x ↔ ∀ r ∈ rs, r.dot (x-a) = 0 := by
  have sub (r : Row K n) : r.dot (x-a) = r.dot x - r.dot a := by
    simp [Row.dot,mul_sub,Finset.sum_sub_distrib]
  constructor
  · intro hx r hr; rw [sub,hx r hr,ha r hr,sub_self]
  · intro hx r hr; have h := hx r hr; rwa [sub,sub_eq_zero,ha r hr] at h

/-- A short-circuiting pivot scan, paired with its number of field zero tests. -/
def measuredFind (test : α → Bool) : List α → Option α × Nat
  | [] => (none,0)
  | a :: as => if test a then (some a,1) else
    let r := measuredFind test as
    (r.1,r.2+1)

theorem measuredFind_spec (test : α → Bool) (xs : List α) :
    (measuredFind test xs).1 = xs.find? test ∧ (measuredFind test xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,by simp [measuredFind]⟩
  | cons a as ih =>
    cases h : test a <;> simp [measuredFind,List.find?,h,ih.1,ih.2]

/-- Count field tests and arithmetic in the concrete dense solver. A pivot eliminates
each remaining coefficient and right hand side with two products and one subtraction.
Back substitution evaluates a dot product and then a subtraction and a division. -/
def measuredSolve [DecidableEq K] : (n : Nat) → List (Row K n) → Option (Tuple K n) × Nat
  | 0, rs =>
    let z := measuredFind (fun r => decide (r.rhs ≠ 0)) rs
    (if z.1.isSome then none else some Fin.elim0, z.2)
  | n+1, rs =>
    let z := measuredFind (fun r => decide (r.head ≠ 0)) rs
    let recResult := measuredSolve n (descend z.1 rs)
    let elimination := if z.1.isSome then 3*(n+1)*rs.length else 0
    let back := if z.1.isSome && recResult.1.isSome then 2*n+2 else 0
    (recResult.1.map (extend z.1), z.2 + recResult.2 + elimination + back)

theorem measuredSolve_result [DecidableEq K] (n : Nat) (rs : List (Row K n)) :
    (measuredSolve n rs).1 = solve n rs := by
  induction n with
  | zero =>
    simp only [measuredSolve,solve,(measuredFind_spec _ rs).1]
    by_cases h : ∀ r ∈ rs, r.rhs = 0
    · have hn : rs.find? (fun r => decide (r.rhs ≠ 0)) = none := List.find?_eq_none.mpr (by simpa using h)
      rw [hn]; simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      rw [ite_eq_left (List.all_eq_true.mpr (by simpa using h))]
    · have hn : (rs.find? (fun r => decide (r.rhs ≠ 0))).isSome := by
        apply Option.isSome_iff_ne_none.mpr; intro e; apply h; simpa using List.find?_eq_none.mp e
      rw [ite_eq_left hn,ite_eq_right (fun he => h (by simpa using List.all_eq_true.mp he))]
  | succ n ih => simp only [measuredSolve,solve,(measuredFind_spec _ rs).1,pivot,ih]

/-- Uniform polynomial bound in the field-operation model, with r rows and n columns. -/
theorem measuredSolve_bound [DecidableEq K] (n : Nat) (rs : List (Row K n)) :
    (measuredSolve n rs).2 ≤ 4*(rs.length+1)*(n+1)^2 := by
  induction n with
  | zero =>
    have h := (measuredFind_spec (fun r : Row K 0 => decide (r.rhs ≠ 0)) rs).2
    simp only [measuredSolve]; omega
  | succ n ih =>
    let z := measuredFind (fun r : Row K (n+1) => decide (r.head ≠ 0)) rs
    have scan : z.2 ≤ rs.length := (measuredFind_spec _ _).2
    have len : (descend z.1 rs).length = rs.length := by cases z.1 <;> simp [descend]
    have recBound := ih (descend z.1 rs)
    rw [len] at recBound
    have elimBound : (if z.1.isSome then 3*(n+1)*rs.length else 0) ≤ 3*(n+1)*rs.length := by split <;> omega
    have backBound : (if z.1.isSome && (measuredSolve n (descend z.1 rs)).1.isSome then 2*n+2 else 0) ≤ 2*n+2 := by split <;> omega
    change z.2 + (measuredSolve n (descend z.1 rs)).2 + _ + _ ≤ _
    calc
      _ ≤ rs.length + 4*(rs.length+1)*(n+1)^2 + 3*(n+1)*rs.length + (2*n+2) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add scan recBound) elimBound) backBound
      _ ≤ _ := by nlinarith [Nat.zero_le (n*rs.length)]

end ZhukCSP.Gaussian
