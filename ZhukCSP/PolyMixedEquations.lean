import ZhukCSP.ParameterFibres
import Mathlib.LinearAlgebra.AffineSpace.Dimension

namespace ZhukCSP.PolyMixed

abbrev Space {I : Type} (p dim : I → Nat) := (i : I) → Tuple (ZMod (p i)) (dim i)

variable {I : Type} [Fintype I] [DecidableEq I] {p dim : I → Nat}

omit [Fintype I] in
theorem foreign_zero (prime : ∀ i, (p i).Prime) {q : Nat} [Fact q.Prime]
    (f : Space p dim →+ ZMod q) (i : I) (ne : p i ≠ q) (z : Tuple (ZMod (p i)) (dim i)) :
    f (Pi.single i z) = 0 := by
  have killed : p i • z = 0 := by ext j; simp [nsmul_eq_mul]
  have eqn := congrArg f (Pi.single_smul (f := fun j => Tuple (ZMod (p j)) (dim j)) i (p i) z)
  rw [killed,Pi.single_zero,map_zero,map_nsmul,nsmul_eq_mul] at eqn
  apply (mul_eq_zero.mp eqn.symm).resolve_left
  exact fun h => ne (((Nat.prime_dvd_prime_iff_eq Fact.out (prime i)).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm)

theorem factors (prime : ∀ i, (p i).Prime) (distinct : Function.Injective p)
    (i : I) (f : Space p dim →+ ZMod (p i)) (x : Space p dim) :
    f x = f (Pi.single i (x i)) := by
  let _ : Fact (p i).Prime := ⟨prime i⟩
  calc
    f x = ∑ j, f (Pi.single j (x j)) := by rw [← map_sum,Finset.univ_sum_single]
    _ = _ := Finset.sum_eq_single i (fun j _ h => foreign_zero prime f j (fun e => h (distinct e)) _)
      (by simp)

theorem characteristic_occurs (prime : ∀ i, (p i).Prime) {q : Nat} [Fact q.Prime]
    (f : Space p dim →+ ZMod q) (onto : Function.Surjective f) : ∃ i, p i = q := by
  by_contra! ne
  obtain ⟨x,hx⟩ := onto 1
  have h : f x = 0 := by
    calc
      _ = ∑ j, f (Pi.single j (x j)) := by rw [← map_sum,Finset.univ_sum_single]
      _ = 0 := Finset.sum_eq_zero (fun j _ => foreign_zero prime f j (ne j) _)
  exact one_ne_zero (hx.symm.trans h)

/-- A black-box membership probe substitutes a whole vector in just one
characteristic. Equation recovery itself probes individual axes therein. -/
def learn (i : I) [Fact (p i).Prime] (test : Space p dim → Bool) (t : Space p dim) :=
  Gaussian.recoverEquation (p i) (fun z => test (Function.update t i z)) (t i)

theorem learn_correct (prime : ∀ i, (p i).Prime) (distinct : Function.Injective p)
    (i : I) [Fact (p i).Prime] (test : Space p dim → Bool) (t : Space p dim)
    (f : Space p dim →+ ZMod (p i)) (c : ZMod (p i))
    (spec : ∀ x, test x = true ↔ f x = c) (miss : test t = false) (x : Space p dim) :
    (learn i test t).dot (x i) = (learn i test t).rhs ↔ test x = true := by
  let g := f.comp (AddMonoidHom.single (fun j => Tuple (ZMod (p j)) (dim j)) i)
  have fac (y : Space p dim) : f y = g (y i) := factors prime distinct i f y
  have law z : test (Function.update t i z) = true ↔ g z = c := by
    rw [spec,fac,Function.update_self]
  have skip : g (t i) ≠ c := by
    intro h; have yes := (spec t).mpr ((fac t).trans h); simp [miss] at yes
  exact (Gaussian.recoverEquation_correct _ _ (g.toZModLinearMap _) c law _ skip _).trans
    ((law _).trans (by rw [spec,fac]))

/-- With a hit and a miss in the zero fibre of a total labelled relaxation,
some input characteristic supports the recovered row on the entire product. -/
theorem recover_fibre (prime : ∀ i, (p i).Prime) (distinct : Function.Injective p)
    {q : Nat} [Fact q.Prime] (R : Space p dim → ZMod q → Prop) (total : ∀ x, ∃ z, R x z)
    (heap : ∀ {x y t a b c}, R x a → R y b → R t c → R (x-y+t) (a-b+c))
    (test : Space p dim → Bool) (spec : ∀ x, test x = true ↔ R x 0)
    {u t} (hit : R u 0) (miss : test t = false) :
    ∃ i, ∃ h : Fact (p i).Prime, ∀ x,
      (@learn I _ p dim i h test t).dot (x i) = (@learn I _ p dim i h test t).rhs ↔ R x 0 := by
  rcases prime_zero_hyperplane q R total heap with none | all | ⟨f,c,onto,eqn⟩
  · exact (none u hit).elim
  · have yes := (spec t).mpr (all t); simp [miss] at yes
  · obtain ⟨i,rfl⟩ := characteristic_occurs prime f onto
    exact ⟨i,inferInstance,fun x => (learn_correct prime distinct i test t f c
      (fun y => (spec y).trans (eqn y)) miss x).trans (spec x)⟩

omit [DecidableEq I] in
/-- Imposing an equation on one characteristic decreases the sum of affine
dimensions whenever an old point is excluded and a new point survives. -/
theorem dimension_drop [∀ i, Fact (p i).Prime]
    (before after : ∀ i, AffineSubspace (ZMod (p i)) (Tuple (ZMod (p i)) (dim i)))
    (le : ∀ i, after i ≤ before i) (hit : ∀ i, (after i).carrier.Nonempty)
    (k : I) {t} (old : t ∈ before k) (miss : t ∉ after k) :
    ∑ i, Module.finrank (ZMod (p i)) (after i).direction <
    ∑ i, Module.finrank (ZMod (p i)) (before i).direction := by
  apply Finset.sum_lt_sum (fun i _ => Submodule.finrank_mono (AffineSubspace.direction_le (le i)))
  exact ⟨k,Finset.mem_univ _,Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty (lt_of_le_of_ne (le k) (fun e => miss (e ▸ old))) (hit k))⟩

end ZhukCSP.PolyMixed
