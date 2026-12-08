import ZhukCSP.PolyMixedTables

namespace ZhukCSP.PolyMixed

open Gaussian

/-- Solve one learned row for its nonzero pivot coordinate. Parameters
are exactly the remaining coordinates, in their original order. -/
def restore [Field K] (r : Row K (n+1)) (i : Fin (n+1)) (y : Tuple K n) : Tuple K (n+1) :=
  let t := ∑ j : Fin n, r.coeff.get (i.succAbove j)*y j
  i.insertNth (α := fun _ => K) ((r.rhs-t)/r.coeff.get i) y

theorem restore_spec [Field K] (r : Row K (n+1)) {i} (nz : r.coeff.get i ≠ 0) (x : Tuple K (n+1)) :
    r.dot x = r.rhs ↔ restore r i (i.removeNth x) = x := by
  rw [Row.dot,Fin.sum_univ_succAbove _ i,restore,Fin.insertNth_eq_iff]
  simp only [Fin.removeNth_apply,div_eq_iff nz]
  constructor
  · intro h; exact ⟨by linear_combination -h,trivial⟩
  · rintro ⟨h,_⟩; linear_combination -h

theorem restore_range [Field K] (r : Row K (n+1)) {i} (nz : r.coeff.get i ≠ 0) (x : Tuple K (n+1)) :
    (∃ y, restore r i y = x) ↔ r.dot x = r.rhs := by
  constructor
  · rintro ⟨y,rfl⟩; apply (restore_spec r nz _).mpr
    have e : i.removeNth (restore r i y) = y := Fin.removeNth_insertNth .. 
    rw [e]
  · intro h; exact ⟨_,(restore_spec r nz x).mp h⟩

/-- In a product of prime blocks, replacing a block with its free variables
decreases the total number of scalar parameters by exactly one. -/
theorem total_dimension_step (dim : Fin k → Nat) (i : Fin k) {n} (h : dim i = n+1) :
    (∑ j, Function.update dim i n j) + 1 = ∑ j, dim j := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin k)) (Function.update dim i n) (Finset.mem_univ i),
    ← Finset.sum_erase_add (Finset.univ : Finset (Fin k)) dim (Finset.mem_univ i),Function.update_self,h]
  have other : ∑ j ∈ Finset.univ.erase i, Function.update dim i n j = ∑ j ∈ Finset.univ.erase i, dim j :=
    Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 ..)
  rw [other]; omega

end ZhukCSP.PolyMixed
