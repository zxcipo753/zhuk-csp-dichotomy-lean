import ZhukCSP.PCFullFiberTerm
import ZhukCSP.AbsorbingDiagonal

namespace ZhukCSP

/-- In the full-fiber case of 7.19, the interpolation term provides a
binary operation absorbing the uncolored relation into the full fibers.
Lemma 7.2 finds a full fiber on the diagonal. -/
theorem pc_full_diagonal [Fintype A] [Nonempty A] [Finite B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) (iv : Idempotent v)
    {R : A → B → B → Prop} (cl : TripleCompatible w v v R) (diag : ∀ x, ∃ a, R a x x)
    (hit : ∃ x y, ∀ a, R a x y) : ∃ x, ∀ a, R a x x := by
  classical
  obtain ⟨t,interp⟩ := pc_full_fiber_term hw cf bf pc
  let args (x y : B) (j : Bool × Option A) := if j.1 = false then x else y
  let f (x y : B) := t.eval (singleAlg v) (args x y)
  let C (p : B × B) (a : A) := R a p.1 p.2
  have comp : Compatible (singleAlg (prodOp v v)) (singleAlg w) C := fun _ x a h => cl a _ _ h
  have first : AlgHom (singleAlg (prodOp v v)) (singleAlg v) Prod.fst := fun _ _ => rfl
  have last : AlgHom (singleAlg (prodOp v v)) (singleAlg v) Prod.snd := fun _ _ => rfl
  let vec (x y : B × B) (j : Bool × Option A) := if j.1 = false then x else y
  have eval (x y : B × B) : t.eval (singleAlg (prodOp v v)) (vec x y) = (f x.1 y.1,f x.2 y.2) := by
    apply Prod.ext
    · apply (hom_term first t (vec x y)).trans; apply congrArg (t.eval (singleAlg v))
      funext j; cases j with | mk s c => cases s <;> rfl
    · apply (hom_term last t (vec x y)).trans; apply congrArg (t.eval (singleAlg v))
      funext j; cases j with | mk s c => cases s <;> rfl
  let E (x y : B) := ∃ a, R a x y
  let U (x y : B) := ∀ a, R a x y
  apply absorbing_diagonal (R := E) (U := U) (f := f) (fun _ _ h => ⟨_,h (Classical.choice inferInstance)⟩) diag
  · intro x; exact (congrArg (t.eval (singleAlg v)) (funext (fun j => ite_self ..))).trans (term_idem (fun _ => iv) t x)
  · rintro x y z d ⟨a,ha⟩ ⟨b,hb⟩
    have h (j : Bool × Option A) : C (vec (x,y) (z,d) j) (if j.1 = false then a else b) := by
      cases j with | mk s c => cases s with | false => exact ha | true => exact hb
    have g := compatible_term comp t h
    rw [eval] at g; exact ⟨_,g⟩
  · rintro x y z d hx ⟨a,ha⟩ b
    have g := term_full_fiber comp interp true (x := (z,d)) (y := (x,y)) ha hx b
    have e : (fun j : Bool × Option A => if j.1 = true then (z,d) else (x,y)) = vec (x,y) (z,d) :=
      funext (fun ⟨s,_⟩ => by cases s <;> rfl)
    rw [e,eval] at g; exact g
  · rintro x y z d ⟨a,ha⟩ hz b
    have g := term_full_fiber comp interp false (x := (x,y)) (y := (z,d)) ha hz b
    change C (t.eval _ (vec (x,y) (z,d))) b at g
    rw [eval] at g; exact g
  · exact hit

end ZhukCSP
