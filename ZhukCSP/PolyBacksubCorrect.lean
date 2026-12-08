import ZhukCSP.PolyBacksubTape

namespace ZhukCSP.PolyFieldTape
open Gaussian PolyGaussian
variable {p : Nat} [Fact p.Prime]

def pivotOf (r : Row (ZMod p) (n+1)) : Pivot p n where
  first := encode r.head
  tail := List.ofFn (fun i : Fin n => encode (r.coeff.get i.succ))
  length := by simp
  rhs := encode r.rhs

private theorem getFn (f : Fin k → A) (j : Fin k) : (Vector.ofFn f).get j = f j := by
  change (Vector.ofFn f)[j.val] = _
  rw [Vector.getElem_ofFn]

theorem pivotOf_row (r : Row (ZMod p) (n+1)) : (pivotOf r).row = r := by
  cases r with
  | mk vec rhs =>
    simp only [Pivot.row,pivotOf,value_encode]
    congr 1; apply Vector.ext; intro j hj
    let i : Fin (n+1) := ⟨j,hj⟩
    change (Vector.ofFn _).get i = vec.get i
    rw [getFn]
    exact Fin.cases rfl (fun b => by simp [List.getElem_ofFn,value_encode]) i

private theorem evalTail (r : Pivot p n) (x : Tuple (ZMod p) n) :
    dotValue (r.tail.map value) (List.ofFn x) = r.row.tail.dot x := by
  have cols : r.tail.map value = List.ofFn (fun i : Fin n => value (r.tail.get ⟨i.val,by rw [r.length]; exact i.isLt⟩)) := by
    apply List.ext_getElem
    · simp [r.length]
    · intro j h g; simp
  rw [cols,dot_ofFn]; unfold Row.dot
  apply Finset.sum_congr rfl; intro i _
  simp [Row.tail,Pivot.row,getFn]

theorem Plan.run_spec (q : Plan p n) (xs : List (Digit p)) (x : Tuple (ZMod p) q.family.dim)
    (input : xs.map value = List.ofFn x) :
    ((q.run (arithmetic p) xs).1.map value) = List.ofFn (q.family.eval x) := by
  induction q generalizing xs with
  | done => simp [Plan.run,Plan.family]
  | @free n old ih =>
    change Tuple (ZMod p) (old.family.dim+1) at x
    have split : List.ofFn x = x 0 :: List.ofFn (Fin.tail x) := List.ofFn_succ
    have source : xs.map value = x 0 :: List.ofFn (Fin.tail x) := input.trans split
    have tail : xs.tail.map value = List.ofFn (Fin.tail x) := by
      cases xs with
      | nil => contradiction
      | cons a as => exact (List.cons.inj source).2
    have head : value (xs.headD (zeroDigit p)) = x 0 := by
      cases xs with
      | nil => contradiction
      | cons a as => exact (List.cons.inj source).1
    have step := ih xs.tail (Fin.tail x) tail
    rw [List.ofFn_succ]
    change value _ :: _ = x 0 :: List.ofFn (fun i => old.family.eval (Fin.tail x) i)
    apply congrArg₂ List.cons
    · simpa only [value,copy_spec] using head
    · exact step
  | @pivot n r old ih =>
    let rest := old.run (arithmetic p) xs
    have good : rest.1.map value = List.ofFn (old.family.eval x) := ih xs x input
    have dp := dot_spec r.tail rest.1
    rw [good,evalTail] at dp
    rw [List.ofFn_succ]
    change value (applyROM (build (·/·)) _ r.first).1 :: rest.1.map value =
      ((r.row.rhs - r.row.tail.dot (old.family.eval x)) / r.row.head) :: _
    rw [(applyROM_spec (·/·) _ _).1]
    change value (applyROM (build (·-·)) r.rhs (dot (arithmetic p) r.tail rest.1).1).1 / value r.first :: _ = _
    rw [(applyROM_spec (·-·) _ _).1,dp,good]
    simp [Pivot.row,Row.head,getFn,Plan.family,forcedHead,extend,Fin.cons_succ]

/-- Extract the actual pivot/free instruction sequence produced by
column elimination. -/
def assemble : (n : Nat) → List (Row (ZMod p) n) → Option (Plan p n)
  | 0,rs => if rs.all (fun r => decide (r.rhs = 0)) then some .done else none
  | n+1,rs =>
    let v := pivot rs
    let rest := assemble n (descend v rs)
    match v with
    | none => rest.map .free
    | some r => rest.map (.pivot (pivotOf r))

theorem assemble_family (n : Nat) (rs : List (Row (ZMod p) n)) :
    (assemble n rs).map Plan.family = parametrize n rs := by
  induction n with
  | zero => unfold assemble parametrize; split <;> rfl
  | succ n ih =>
    simp only [assemble,parametrize]
    rw [← ih (descend (pivot rs) rs)]
    cases pivot rs with
    | none => cases assemble n (descend none rs) <;> rfl
    | some r => cases assemble n (descend (some r) rs) <;> simp [Plan.family,pivotOf_row]

end ZhukCSP.PolyFieldTape
