import ZhukCSP.TaylorObstruction
import ZhukCSP.Reductions
import ZhukCSP.FinitePolInv

namespace ZhukCSP

/-- The idempotent polymorphisms, using arbitrary input labels for compositions. -/
def pinnedClone (T : Template S A) : IdemClone A where
  mem X f := (∀ r (x : X → Tuple A (S.ar r)), (∀ i, T.rel r (x i)) →
    T.rel r (fun j => f (fun i => x i j))) ∧ ∀ a, f (fun _ => a) = a
  proj i := ⟨fun _ _ h => h i,fun _ => rfl⟩
  comp := fun hf hg => ⟨fun r x hx => hf.1 r _ (fun i => (hg i).1 r x hx),
    fun a => (congrArg _ (funext (fun i => (hg i).2 a))).trans (hf.2 a)⟩
  idem := And.right

theorem withPins_wnu_iff [Fintype A] (T : Template S A) (w : Op A m) :
    (Poly (withPins T) w ∧ IsWNU w) ↔ (Poly T w ∧ IsWNU w) := by
  rw [pins_poly_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.2.1⟩,h.2⟩⟩

/-- For the convention allowing a nonidentity diagonal, postcompose with
its inverse endomorphism on the finite core. -/
theorem core_normalize_spikes [Fintype A] {T : Template S A} (core : IsCore T)
    {w : Op A m} (hp : Poly T w) (arity : 2 ≤ m)
    (spikes : ∀ a b i j, w (spike i a b) = w (spike j a b)) :
    ∃ v : Op A m, Poly (withPins T) v ∧ IsWNU v := by
  let d (a : A) := w (fun _ => a)
  have hd : Hom T T d := fun r x h => hp r (fun _ => x) (fun _ => h)
  obtain ⟨g,hg,inv⟩ := core_inverse core hd
  exact ⟨g ∘ w,(pins_poly_iff ..).2 ⟨fun r x h => hg r _ (hp r x h),inv⟩,
    arity,inv,fun a b i j => congrArg g (spikes a b i j)⟩

structure BooleanFactor (T : Template S A) where
  dim : Nat
  positive : 0 < dim
  domain : Set (Tuple A dim)
  q : domain → Bool
  onto : Function.Surjective q
  project {n : Nat} (f : Op A n) (hf : Poly T f) : ∃ i : Fin n, ∀ x : Fin n → domain,
    ∃ y : domain, (∀ j, y.val j = f (fun l => (x l).val j)) ∧ q y = q (x i)

/-- Binary polymorphism tables supply the interpreting power, of dimension |A|². -/
theorem boolean_factor_of_no_wnu [Fintype A] {T : Template S A}
    (none : ∀ n (w : Op A n), Poly T w → ¬ IsWNU w) :
    ∃ F : BooleanFactor (withPins T), F.dim = Fintype.card A ^ 2 := by
  classical
  let C := pinnedClone T
  obtain ⟨c,norm,law⟩ := C.projection_factor
    (fun _ f hf => no_taylor_poly_of_no_wnu none f hf.1)
  have nonempty : Nonempty A := by
    by_contra empty
    have eqp : (⟨_,C.proj (0 : Fin 2)⟩ : C.Binary) = ⟨_,C.proj 1⟩ :=
      Subtype.ext (funext (fun v => (empty ⟨v 0⟩).elim))
    exact Fin.zero_ne_one ((norm 0).symm.trans ((congrArg c eqp).trans (norm 1)))
  let e := Fintype.equivFin (Tuple A 2)
  let D : Set (Tuple A (Fintype.card (Tuple A 2))) := {v | C.mem _ (v ∘ e)}
  let bin (x : D) : C.Binary := ⟨_,x.property⟩
  let q (x : D) := finTwoEquiv (c (bin x))
  have sur : Function.Surjective q := by
    intro b
    let j := finTwoEquiv.symm b
    let x (i : Fin (Fintype.card (Tuple A 2))) := e.symm i j
    have eqn : x ∘ e = fun z => z j := funext (fun z => by simp [x])
    let d : D := ⟨x,by change C.mem _ (x ∘ e); rw [eqn]; exact C.proj j⟩
    have be : bin d = ⟨_,C.proj j⟩ := Subtype.ext eqn
    exact ⟨d,by simp [q,be,norm,j]⟩
  have dim : Fintype.card (Tuple A 2) = Fintype.card A ^ 2 := by simp [Tuple]
  refine ⟨⟨_,Fintype.card_pos,D,q,sur,?_⟩,dim⟩
  intro n f hf
  have mem : C.mem _ f := (pins_poly_iff ..).1 hf
  obtain ⟨i,hi⟩ := law n f mem
  refine ⟨i,fun x => ?_⟩
  let y : D := ⟨fun j => f (fun l => (x l).val j),C.comp (g := fun l => (bin (x l)).val)
    mem (fun l => (bin (x l)).property)⟩
  exact ⟨y,fun _ => rfl,congrArg finTwoEquiv (hi (bin ∘ x))⟩

end ZhukCSP
