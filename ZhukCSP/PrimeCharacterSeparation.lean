import ZhukCSP.LinearStrategyBlocks
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Radical.Basic

namespace ZhukCSP

/-- A finite abelian group annihilated by a squarefree integer has enough
surjective prime-field characters to separate all its points. -/
theorem separating_prime_character [AddCommGroup G] [Finite G] {d : Nat} (sq : Squarefree d)
    (kill : ∀ z : G, d • z = 0) {x y : G} (ne : x ≠ y) :
    ∃ (p : Nat), p.Prime ∧ ∃ f : G →+ ZMod p, Function.Surjective f ∧ f x ≠ f y := by
  classical
  obtain ⟨I,_,p,hp,n,⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  obtain ⟨i,diff⟩ : ∃ i, E x i ≠ E y i := by
    by_contra! none; exact ne (E.injective (DFinsupp.ext none))
  let f : G →+ ZMod (p i ^ n i) := (DFinsupp.evalAddMonoidHom i).comp E.toAddMonoidHom
  have onto : Function.Surjective f := by
    intro b
    refine ⟨E.symm (DFinsupp.single i b),?_⟩
    change (E (E.symm _) : _) i = b
    rw [E.apply_symm_apply,DFinsupp.single_eq_same]
  have nz : n i ≠ 0 := by
    intro h
    have one : p i ^ n i = 1 := by rw [h,pow_zero]
    have sub : Subsingleton (ZMod (p i ^ n i)) := one ▸ (inferInstance : Subsingleton (ZMod 1))
    exact diff (sub.elim _ _)
  obtain ⟨b,hb⟩ := onto 1
  have e : d • (1 : ZMod (p i ^ n i)) = 0 := by rw [← hb,← map_nsmul,kill,map_zero]
  have div := (ZMod.natCast_eq_zero_iff d (p i ^ n i)).mp (by simpa using e)
  have exp := (Nat.squarefree_pow_iff (hp i).ne_one nz).mp (sq.squarefree_of_dvd div)
  refine ⟨p i ^ n i,?_,f,onto,diff⟩
  simpa [exp.2] using hp i

/-- All prime-coordinate products at this arity and all their additive
subquotients are killed by the same squarefree integer. -/
noncomputable def strategyExponent (m : Nat) := UniqueFactorizationMonoid.radical (m+1)

theorem strategyExponent_squarefree (m : Nat) : Squarefree (strategyExponent m) :=
  UniqueFactorizationMonoid.squarefree_radical

theorem primeCoordinates_killed {w : Op A (m+2)} (hw : Idempotent w)
    (x : (i : PrimeSumCoordinate w) → ZMod i.prime) : strategyExponent m • x = 0 := by
  funext i
  obtain ⟨a,ha⟩ := i.onto 1
  have e := (i.hom () (fun _ => a)).symm.trans (congrArg i.label (hw a))
  change sumOp (m+2) (fun _ => i.label a) = i.label a at e
  simp only [ha,sumOp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  have div : i.prime ∣ m+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    simpa only [Nat.cast_succ,add_eq_right] using e)
  have h : i.prime ∣ strategyExponent m := by
    apply (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible i.primality (by omega)).mpr div
  change strategyExponent m • x i = 0
  rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff ..).mpr h,zero_mul]

end ZhukCSP
