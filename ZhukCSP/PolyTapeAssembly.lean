import ZhukCSP.PolySingleSlice

namespace ZhukCSP.PolyFieldTape

open Gaussian PolyGaussian
variable {p : Nat} [Fact p.Prime]

theorem storeDigit_eq (x : ZMod p) : (storeDigit x).1 = encode x := by
  apply Subtype.ext
  apply List.ext_getElem
  · simpa only [storeDigit,encode,List.length_replicate] using (marks_spec x.val).1
  · intros; apply Subsingleton.elim

private theorem input_digits (x : Fin n → ZMod p) (xs : List (Fin n)) :
    (storeInput x xs).1 = xs.map (fun i => encode (x i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [storeInput,storeDigit_eq,ih,List.map_cons]

/-- Materialize one learned row once before looking for its first nonzero
digit. The input encoder, coefficient scan and pivot descriptor share the
same stored suffix. -/
def assembleRow (r : Row (ZMod p) n) : Option (Plan p n) × Nat :=
  let xs := storeInput r.coeff.get (List.finRange n)
  have size : xs.1.length = n := by simp only [xs,input_digits,List.length_map,List.length_finRange]
  let rhs := storeDigit r.rhs
  let out := digitSlice rhs.1 n xs.1 size
  (out.1,xs.2+rhs.2+out.2+1)

theorem assembleRow_ok (r : Row (ZMod p) n) : (assembleRow r).1 = assemble n [r] := by
  dsimp only [assembleRow]
  have digits := input_digits r.coeff.get (List.finRange n)
  rw [← List.ofFn_eq_map] at digits
  exact Eq.trans (by congr 2; exact storeDigit_eq _) (digitSlice_ok r.rhs n r rfl)

theorem assembleRow_bits (r : Row (ZMod p) n) : (assembleRow r).2 ≤ (n+2)*(12*p+12) := by
  let xs := storeInput r.coeff.get (List.finRange n)
  have h : xs.1.length = n := by simp [xs,input_digits]
  have scan := digitSlice_bits (storeDigit r.rhs).1 n xs.1 h
  have rhs := storeDigit_bits r.rhs
  have input := storeInput_bits r.coeff.get (List.finRange n)
  rw [List.length_finRange] at input
  change xs.2+_+_+1 ≤ _
  change xs.2 ≤ _ at input
  nlinarith

end ZhukCSP.PolyFieldTape
