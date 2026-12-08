import ZhukCSP.PCStrategyPairs

namespace ZhukCSP

/-- The interpolation matrix in 7.18. A column belongs to one of two
halves. One half is held constant and the other half lists the carrier,
with one extra place for the requested value. -/
def fiberColumn (i : Bool × A × A) (j : Bool × Option A) : A :=
  if j.1 = i.1 then i.2.1 else j.2.getD i.2.2

theorem pc_full_fiber_term [Fintype A] [Nonempty A] {w : Op A m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) :
    ∃ t : Term (oneOpSig m) (Bool × Option A), ∀ (s : Bool) (a b : A),
      t.eval (singleAlg w) (fiberColumn (s,a,b)) = b := by
  classical
  let I := Bool × A × A
  let X := Term (oneOpSig m) (Bool × Option A)
  let M : Alg (oneOpSig m) X := ⟨Term.app⟩
  let g (i : I) (t : X) := t.eval (singleAlg w) (fiberColumn i)
  have hom (i : I) : AlgHom M (singleAlg w) (g i) := fun _ _ => rfl
  let : Nonempty X := ⟨.var (false,none)⟩
  have onto (i : I) : Function.Surjective (g i) := by
    intro c; refine ⟨.var (!i.1,some c),?_⟩
    simp [g,Term.eval,fiberColumn]
  obtain ⟨t,ht⟩ := realize_pc_pairs (fun _ : I => hw) (fun _ => cf) (fun _ => bf)
    (fun _ _ _ => Or.inl pc) hom onto (fun i => i.2.2) (by
      intro i j
      by_cases e : i.1 = j.1
      · refine ⟨.var (!i.1,none),?_,?_⟩ <;> simp [g,Term.eval,fiberColumn,e]
      · let R (a b : A) := ∃ t : X, g i t = a ∧ g j t = b
        have cl : Compatible (singleAlg w) (singleAlg w) R := by
          intro s x y h; choose t l r using h
          exact ⟨M.op s t,(hom i s t).trans (congrArg w (funext l)),(hom j s t).trans (congrArg w (funext r))⟩
        have sd : Subdirect R := ⟨fun a => by obtain ⟨t,h⟩ := onto i a; exact ⟨_,t,h,rfl⟩,
          fun b => by obtain ⟨t,h⟩ := onto j b; exact ⟨_,t,rfl,h⟩⟩
        have centre : IsCentral w {a | ∀ b, R a b} := ⟨hw,A,inferInstance,inferInstance,w,R,hw,sd,cl,bf,fun _ => Iff.rfl⟩
        have row : ∀ b, R i.2.1 b := by
          intro b; refine ⟨.var (i.1,some b),?_,?_⟩ <;> simp [g,Term.eval,fiberColumn,e]
        exact Set.eq_univ_iff_forall.mp (cf _ centre ⟨_,row⟩) i.2.2 j.2.2)
  exact ⟨t,fun s a b => ht (s,a,b)⟩

/-- One half of the interpolating term can receive any allowed pair.
A full fiber on the other half then supplies every output value. -/
theorem term_full_fiber {v : Op B m} {w : Op A m} {R : B → A → Prop}
    (cl : Compatible (singleAlg v) (singleAlg w) R) {t : Term (oneOpSig m) (Bool × Option A)}
    (interp : ∀ s a b, t.eval (singleAlg w) (fiberColumn (s,a,b)) = b)
    (s : Bool) {x y : B} {a : A} (hx : R x a) (hy : ∀ b, R y b) (b : A) :
    R (t.eval (singleAlg v) (fun j => if j.1 = s then x else y)) b := by
  rw [← interp s a b]
  apply compatible_term cl t
  intro j
  by_cases e : j.1 = s
  · simpa [fiberColumn,e] using hx
  · simpa [fiberColumn,e] using hy (j.2.getD b)

end ZhukCSP
