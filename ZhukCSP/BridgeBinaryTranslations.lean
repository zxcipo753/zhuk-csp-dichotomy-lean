import ZhukCSP.BridgeEdgeCancellation

namespace ZhukCSP.Simplified

variable {A : Type} [Fintype A] {w : Op A n} {E : A → A → Prop}

/-- Fix all but two arguments of the WNU at the same element. In a block
with full pair support, the result is a loop whose translations preserve
the bridge when applied coordinatewise. -/
theorem full_bridge_binary_translations (hw : SpecialWNU w) (F : DiagonalBridge w E)
    (full : ∀ a b, E a b) (z : A) :
    ∃ q : A → A → A, (∀ x, q z x = x) ∧ (∀ x, q x z = x) ∧
      (∀ x, Function.Bijective (q x)) ∧ (∀ y, Function.Bijective (fun x => q x y)) ∧
      ∀ {a b c d i j k l}, F.rel a b c d → F.rel i j k l → F.rel (q a i) (q b j) (q c k) (q d l) := by
  classical
  let i : Fin n := ⟨0,by have := hw.1.1; omega⟩
  let j : Fin n := ⟨1,by have := hw.1.1; omega⟩
  have ne : i ≠ j := by simp [i,j]
  let t (a b : A) (k : Fin n) := if k=i then a else if k=j then b else z
  let q (a b : A) := w (t a b)
  have exc (a : A) (k) := bridge_exception hw F (fun _ _ _ _ => full _ _) (fun d => full d d) (full a z) k
  have injR (a : A) : Function.Injective (q a) := by
    intro b c e
    have set (d : A) : Function.update (t a z) j d = t a d := by
      funext k; by_cases h : k=j
      · subst k; simp [t,ne.symm]
      · simp [t,h,Function.update_of_ne]
    exact bridge_cancel_edge hw.1 F (full b c) (t a z) j (by rw [set,set]; exact e)
  have injL (b : A) : Function.Injective (fun a => q a b) := by
    intro a c e
    have set (d : A) : Function.update (t z b) i d = t d b := by
      funext k; by_cases h : k=i
      · subst k; simp [t]
      · simp [t,h,Function.update_of_ne]
    exact bridge_cancel_edge hw.1 F (full a c) (t z b) i (by rw [set,set]; exact e)
  refine ⟨q,fun a => ?_,fun a => ?_,fun a => ⟨injR a,Finite.surjective_of_injective (injR a)⟩,
    fun a => ⟨injL a,Finite.surjective_of_injective (injL a)⟩,?_⟩
  · have eqn : t z a = spike j z a := by
      funext k; by_cases h : k=i
      · subst k; simp [t,spike,ne]
      · simp [t,spike,h]
    exact (congrArg w eqn).trans (exc _ _)
  · have eqn : t a z = spike i z a := by funext k; simp [t,spike]
    exact (congrArg w eqn).trans (exc _ _)
  · intro a b c d u v s r row other
    apply F.closed (t a u) (t b v) (t c s) (t d r)
    intro k
    by_cases h : k=i
    · simpa [t,h] using row
    · by_cases g : k=j
      · simpa [t,h,g,ne.symm] using other
      · simpa [t,h,g] using F.diag z z

end ZhukCSP.Simplified

