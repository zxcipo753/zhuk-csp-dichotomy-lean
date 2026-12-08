import ZhukCSP.StarDifferencePowers
import ZhukCSP.LinearAndPCBridgeTests
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Finiteness.Basic

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- A prime divisor of one nontrivial block order annihilates every block.
The element guaranteed by Cauchy's theorem supplies an unequal pair for
the same compatible multiple relation on the whole algebra. -/
theorem StarGroupData.prime_annihilator (D : StarGroupData X)
    (irr : IrreducibleCongruence (equalityCongruence (algebra X))) :
    ∃ (p : Nat), p.Prime ∧ ∀ u, ∀ G : BridgeGroupChart {v : X // D.theta.r u v}
      (fun a b c d => D.rel a.val b.val c.val d.val), let _ := G.group; ∀ x : {v : X // D.theta.r u v}, p • x = 0 := by
  classical
  obtain ⟨a,b,h,ne⟩ := irr
  let B := {v : X // D.theta.r a v}
  let x : B := ⟨a,D.theta.refl _⟩
  let y : B := ⟨b,(D.star a b).mpr h⟩
  let _ : Nontrivial B := ⟨x,y,fun e => ne (congrArg Subtype.val e)⟩
  let _ : Fintype B := Fintype.ofFinite _
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (n := Fintype.card B) (ne_of_gt Fintype.one_lt_card)
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨Ga⟩ := D.charts a
  let _ : AddCommGroup B := Ga.group
  obtain ⟨z,order⟩ := exists_prime_addOrderOf_dvd_card (G := B) p dvd
  have kill : p • z = 0 := order ▸ addOrderOf_nsmul_eq_zero z
  have nz : z ≠ 0 := fun eqn => hp.ne_one (order.symm.trans (AddMonoid.addOrderOf_eq_one_iff.mpr eqn))
  have off : ∃ c d, D.multiple p c d d ∧ c ≠ d :=
    ⟨z.val,(0 : B).val,(D.multiple_chart a Ga p z 0 0).mpr (by simpa using kill.symm),
      fun e => nz (Subtype.ext e)⟩
  refine ⟨p,hp,fun u G => ?_⟩
  let _ := G.group
  change ∀ v : {s : X // D.theta.r u s}, p • v = 0
  intro v
  let o : {s : X // D.theta.r u s} := 0
  have chain := D.uniform_multiple off (D.theta.trans (D.theta.symm v.property) o.property)
  have eqn := (D.multiple_chart u G p v o o).mp chain
  simpa only [o,sub_zero,add_zero] using eqn.symm

/-- Finite elementary Abelian groups have additive coordinates, including
the zero-dimensional case. -/
theorem elementary_group_chart (p : Nat) [Fact p.Prime] (A : Type) [AddCommGroup A] [Finite A]
    (kill : ∀ a : A, p • a = 0) : ∃ n, Nonempty (A ≃+ (Fin n → ZMod p)) := by
  classical
  let modA : Module (ZMod p) A := AddCommGroup.zmodModule kill
  let basis := @Module.finBasis (ZMod p) A _ _ modA (Module.Free.of_divisionRing (ZMod p) A)
    inferInstance (Module.Finite.of_finite (R := ZMod p) (M := A))
  exact ⟨_,⟨basis.equivFun.toAddEquiv⟩⟩

theorem StarGroupData.linear (D : StarGroupData X)
    (irr : IrreducibleCongruence (equalityCongruence (algebra X))) : LinearEquality X := by
  classical
  obtain ⟨p,hp,kill⟩ := D.prime_annihilator irr
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨irr,D.theta,D.star,p,hp,D.rel,D.closed,fun _ _ _ _ h => D.support h,fun u => ?_⟩
  let B := {v : X // D.theta.r u v}
  obtain ⟨G⟩ := D.charts u
  let _ : AddCommGroup B := G.group
  obtain ⟨_,⟨e⟩⟩ := elementary_group_chart p B (kill u G)
  exact ⟨_,e.toEquiv,fun a b c d => (G.difference a b c d).trans
    (by change a-b = c-d ↔ e a - e b = e c - e d; rw [← map_sub,← map_sub,e.injective.eq_iff])⟩

/-- Lemma 7 for the equality congruence on any finite special-WNU
quotient, including proper stars. The bridge may twist differences before
normalization. -/
theorem linear_iff_nonrigid (irr : IrreducibleCongruence (equalityCongruence (algebra X))) :
    LinearEquality X ↔ ¬ RigidDiagonal (equalityCongruence (algebra X)) :=
  ⟨linear_not_rigid,fun h => (nonrigid_star_group_data irr h).some.linear irr⟩

end ZhukCSP.Simplified

