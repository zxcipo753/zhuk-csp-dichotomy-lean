import ZhukCSP.StrongFactorSteps
import ZhukCSP.LinkedFreeRelations

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- An isomorphism with a prime sum algebra yields the global linear
congruence of §2.2, including the same four-ary relation on every block. -/
theorem linear_of_prime_presentation {p : Nat} (hp : p.Prime) (e : X ≃ ZMod p)
    (law : ∀ x, e (X.op x) = ∑ j, e (x j)) : LinearEquality X := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let v := sumOp (K := ZMod p) (m+2)
  have hom : AlgHom (algebra X) (singleAlg v) e := fun _ x => law x
  have hv := special_wnu_image X.special hom e.surjective
  have back : AlgHom (singleAlg v) (algebra X) e.symm := by
    intro s x; apply e.injective; rw [e.apply_symm_apply]
    exact (congrArg v (funext (fun j => (e.apply_symm_apply (x j)).symm))).trans (law _).symm
  have reflStar (a b : X) : congruenceStar (equalityCongruence (algebra X)) a b := by
    intro R extn
    have ext' : StrictExtension (equalityCongruence (singleAlg v)) (fun u v => R (e.symm u) (e.symm v)) := {
      closed := by
        intro s x y h
        rw [back s x,back s y]; exact extn.closed s _ _ h
      stable := fun eq₁ eq₂ h => eq₁ ▸ eq₂ ▸ h
      contains := fun x y eqn => eqn ▸ extn.contains _ _ rfl
      strict := by obtain ⟨x,y,h,ne⟩ := extn.strict
                   exact ⟨e x,e y,by simpa using h,fun eqn => ne (e.injective eqn)⟩ }
    simpa using prime_equality_star p m hv.1.2.1 (e a) (e b) _ ext'
  let σ := universalCongruence (algebra X)
  let S (a b c d : X) := e a - e b = e c - e d
  refine ⟨⟨e.symm 0,e.symm 1,reflStar _ _,fun h => zero_ne_one (e.symm.injective h)⟩,σ,fun a b =>
    iff_of_true trivial (reflStar a b),p,hp,S,?_,fun _ _ _ _ _ => ⟨trivial,trivial,trivial⟩,fun a => ?_⟩
  · intro a b c d h; unfold S at *
    rw [law,law,law,law,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => h i)
  · let g : {b : X // σ.r a b} ≃ (Fin 1 → ZMod p) :=
      ⟨fun x _ => e x.val,fun y => ⟨e.symm (y 0),trivial⟩,fun x => Subtype.ext (e.symm_apply_apply _),
        fun y => funext (fun i => (e.apply_symm_apply _).trans (congrArg y (Subsingleton.elim _ _)))⟩
    exact ⟨1,g,fun x y z t => ⟨fun eqn => funext (fun _ => eqn),fun eqn => congrFun eqn 0⟩⟩

/-- A polynomially complete algebra cannot carry the invariant difference
relation of a nontrivial linear star block. Two diagonal pairs of rows
would allow a polynomial to send exactly one of their four columns outside. -/
theorem linear_not_polynomially_complete (h : LinearEquality X) : ¬ PolynomiallyComplete (algebra X) := by
  classical
  rintro pc
  obtain ⟨⟨a,b,ab,ne⟩,δ,star,p,_,R,cl,_,blocks⟩ := h
  obtain ⟨n,e,law⟩ := blocks a
  let u : {b : X // δ.r a b} := ⟨a,δ.refl _⟩
  let v : {b : X // δ.r a b} := ⟨b,(star _ _).mpr ab⟩
  have diag (x) : R x x x x := by
    obtain ⟨_,_,l⟩ := blocks x
    let t : {y : X // δ.r x y} := ⟨x,δ.refl _⟩
    exact (l t t t t).mpr rfl
  let rows : Set (Fin 4 → X) := {x | R (x 0) (x 1) (x 2) (x 3)}
  have closed : PowerClosed (algebra X) rows := fun _ x hx => cl _ _ _ _ hx
  let xx : Fin 4 → X := ![b,b,a,a]
  let yy : Fin 4 → X := ![b,a,b,a]
  have first : xx ∈ rows := (law v v u u).mpr (by simp)
  have second : yy ∈ rows := (law v u v u).mpr rfl
  let f : Op X 2 := fun x => if x 0 = b ∧ x 1 = b then b else a
  have mem (i : Fin 2) : (![xx,yy] i) ∈ rows := by fin_cases i <;> assumption
  have out := polynomial_preserves_reflexive_power closed diag (pc 2 f) ![xx,yy] mem
  change a ≠ b at ne
  have forbidden : R b a a a := by simpa [rows,f,xx,yy,ne] using out
  have eqn := (law v u u u).mp forbidden
  exact ne (congrArg Subtype.val (e.injective (sub_eq_zero.mp (eqn.trans (sub_self _)))).symm)

end ZhukCSP.Simplified
