import ZhukCSP.BridgeCore

namespace ZhukCSP.Simplified

variable {A : Type} {w : Op A n} {E : A → A → Prop}

/-- Changing an edge in one input gives the same equality test in every
context. Only that edge is needed on the pair diagonal of the bridge. -/
theorem bridge_slice_test (F : DiagonalBridge w E) {a b} (edge : E a b) (i : Fin n) (x y : Tuple A n) :
    w (Function.update x i a) = w (Function.update x i b) ↔
    w (Function.update y i a) = w (Function.update y i b) := by
  apply F.detects
  apply F.closed
  intro j
  by_cases h : j = i
  · subst j; simpa only [Function.update_self] using F.identical edge
  · simpa only [Function.update_of_ne h] using F.diag (x j) (y j)

/-- Every translation is injective on each supported pair. Propagate a
collapsed pair first between contexts, then between the positions of the
WNU, and finally along the cube from the first constant to the second. -/
theorem bridge_cancel_edge (hw : IsWNU w) (F : DiagonalBridge w E) {a b}
    (edge : E a b) (x : Tuple A n) (i : Fin n)
    (eqn : w (Function.update x i a) = w (Function.update x i b)) : a = b := by
  classical
  have test (k : Fin n) (y : Tuple A n) : w (Function.update y k a) = w (Function.update y k b) := by
    have go := (bridge_slice_test F edge i x (fun _ => a)).mp eqn
    have conv (j : Fin n) (v : A) : Function.update (fun _ => a) j v = spike j a v := by
      funext t; by_cases e : t = j <;> simp [e,spike,Function.update_of_ne]
    rw [conv,conv] at go
    apply (bridge_slice_test F edge k y (fun _ => a)).mpr
    rw [conv,conv,hw.2.2 a a k i,hw.2.2 a b k i]; exact go
  let vals (s : Finset (Fin n)) (k : Fin n) := if k ∈ s then b else a
  have cube (s : Finset (Fin n)) : w (vals s) = a := by
    induction s using Finset.induction_on with
    | empty => simpa only [vals,Finset.notMem_empty,ite_false] using hw.2.1 a
    | insert k s hk ih =>
      have pre : Function.update (vals s) k a = vals s := by
        funext t; by_cases h : t=k <;> simp [vals,h,hk,Function.update_of_ne]
      have post : Function.update (vals s) k b = vals (insert k s) := by
        funext t; by_cases h : t=k <;> simp [vals,h,Function.update_of_ne]
      exact ((congrArg w post).symm.trans ((test k (vals s)).symm.trans ((congrArg w pre).trans ih)))
  simpa only [vals,Finset.mem_univ,ite_true,hw.2.1 b] using (cube Finset.univ).symm

/-- The special identity makes each one-exception translation a retraction.
On a supported edge its value is the exceptional input. -/
theorem bridge_exception (hw : SpecialWNU w) (F : DiagonalBridge w E)
    (cl : Compatible (singleAlg w) (singleAlg w) E) (refl : ∀ x, E x x)
    {a b} (ba : E b a) (i : Fin n) : w (spike i a b) = b := by
  let c := w (spike i a b)
  have bc : E b c := by
    have rows (j : Fin n) : E b (spike i a b j) := by
      by_cases e : j=i
      · simpa [spike,e] using refl b
      · simpa [spike,e] using ba
    exact (hw.1.2.1 b) ▸ (show E (w fun _ => b) c from cl () _ _ rows)
  have conv (d : A) : Function.update (fun _ => a) i d = spike i a d := by
    funext j; by_cases h : j=i <;> simp [h,spike,Function.update_of_ne]
  exact (bridge_cancel_edge hw.1 F bc (fun _ => a) i (by rw [conv,conv]; exact (hw.2 a b i).symm)).symm

/-- A symmetric compatible support becomes transitive within a full
diagonal block. Place the two incident edges in distinct input positions. -/
theorem bridge_support_transitive (hw : SpecialWNU w) (F : DiagonalBridge w E)
    (cl : Compatible (singleAlg w) (singleAlg w) E) (refl : ∀ x, E x x) (sym : ∀ {a b}, E a b → E b a) :
    ∀ {a b c}, E a b → E b c → E a c := by
  let i : Fin n := ⟨0,by have := hw.1.1; omega⟩
  let j : Fin n := ⟨1,by have := hw.1.1; omega⟩
  have ne : i ≠ j := by simp [i,j]
  intro a b c ab bc
  have r (k : Fin n) : E (spike i b a k) (spike j b c k) := by
    by_cases h : k=i
    · subst k; simpa [spike,ne] using ab
    · by_cases g : k=j
      · subst k; simpa [spike,ne.symm] using bc
      · simpa [spike,h,g] using refl b
  exact (bridge_exception hw F cl refl ab i) ▸ (bridge_exception hw F cl refl (sym bc) j) ▸
    (show E (w (spike i b a)) (w (spike j b c)) from cl () _ _ r)

end ZhukCSP.Simplified

