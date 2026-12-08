import ZhukCSP.RelativeCrucialRectangles

namespace ZhukCSP.Simplified

variable {I : Type} [DecidableEq I] {Y : I → StrategyCarrier m} {R : Set ((j : I) → Y j)}

/-- A section at a column, with the tail represented by a full tuple.
The dummy value in the distinguished position is overwritten. -/
def rowSection (R : Set ((j : I) → Y j)) (i : I) (a : Y i) (z : (j : I) → Y j) :=
  Function.update z i a ∈ R

theorem rowSection_compatible (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R) (i : I) :
    Compatible (algebra (Y i)) (singleAlg (piOp fun j => (Y j).op)) (rowSection R i) := by
  intro k a z h
  have eqn : Function.update (piOp (fun j => (Y j).op) z) i ((Y i).op a) =
      piOp (fun j => (Y j).op) (fun l => Function.update (z l) i (a l)) := by
    funext j; by_cases e : j=i
    · subst j; simp [piOp]
    · simp [piOp,Function.update_of_ne e]
  change Function.update (piOp (fun j => (Y j).op) z) i ((Y i).op a) ∈ R
  rw [eqn]
  exact cl k _ h

theorem rowSection_onto (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) : ∀ a, ∃ z, rowSection R i a z := by
  intro a; obtain ⟨x,rx,rfl⟩ := sub i a
  exact ⟨x,by simpa [rowSection] using rx⟩

theorem rowSection_rectangular {i : I} (rect : cornerExtension {i} R = R) : RectangularAt (rowSection R i) := by
  intro a b x y ax bx by'
  change Function.update y i a ∈ R
  rw [← rect]
  have splice (a b : Y i) (x y : (j : I) → Y j) :
      spliceTuple {i} (Function.update y i a) (Function.update x i b) = Function.update x i a := by
    funext j; by_cases e : j=i
    · subst j; simp [spliceTuple]
    · simp [spliceTuple,e]
  exact ⟨Function.update x i b,(splice a b x y).symm ▸ ax,bx,(splice b a y x).symm ▸ by'⟩

/-- The actual incidence congruence on the original column. Membership is
equivalent to sharing a literal tail; a row can be changed along any such pair. -/
def rowColumnKernel (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) (rect : cornerExtension {i} R = R) : Congruence (algebra (Y i)) :=
  rectangularCongruence (rowSection_compatible cl i) (rowSection_onto sub i) (rowSection_rectangular rect)

theorem column_kernel_update (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) (rect : cornerExtension {i} R = R)
    {x} (rx : x ∈ R) (a : Y i) : (rowColumnKernel cl sub i rect).r (x i) a ↔ Function.update x i a ∈ R := by
  have old : rowSection R i (x i) x := by simpa [rowSection] using rx
  refine ⟨fun ⟨y,xy,ay⟩ => rowSection_rectangular rect ay xy old,fun h => ⟨x,old,h⟩⟩

theorem same_tail_column_kernel (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) (rect : cornerExtension {i} R = R)
    {x y} (rx : x ∈ R) (ry : y ∈ R) (tail : ∀ j, j ≠ i → x j = y j) :
    (rowColumnKernel cl sub i rect).r (x i) (y i) := by
  apply (column_kernel_update cl sub i rect rx _).mpr
  have eqn : Function.update x i (y i) = y := by
    funext j; by_cases e : j=i
    · subst j; simp
    · simpa [Function.update_of_ne e] using tail j e
  exact eqn.symm ▸ ry

end ZhukCSP.Simplified

