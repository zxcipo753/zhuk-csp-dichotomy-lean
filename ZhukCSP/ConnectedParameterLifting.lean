import ZhukCSP.CoverPrimeRestriction
import ZhukCSP.GlobalCongruenceStars

namespace ZhukCSP.Simplified

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- A missing parameter and condition (7) of Theorem 44 give cruciality
in that parameter fibre, hence critical tuples in *every* original row. -/
theorem parameter_fibre_crucial {read : DomainAssignment D → Q} {φ : G → Q} {g : G}
    (miss : ¬ ∃ x ∈ tableSolutions net D, read x = φ g)
    (weaken : ∀ r, ∃ x : DomainAssignment D, read x = φ g ∧ (∀ s, s ≠ r → (net s).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    CrucialRows net D w {x | read x = φ g} :=
  ⟨fun ⟨x,e,h⟩ => miss ⟨x,h,e⟩,weaken⟩

/-- Theorem 44 for a linked connected original instance. Condition (7)
delivers all the critical tuples. The parameter homomorphism may identify
different parameters, and the original solution projections may be proper. -/
theorem connected_parameter_hyperplane [AddCommGroup G] {qop : Op Q (m+2)}
    (read : DomainAssignment D → Q) (φ : G → Q) (hg : Idempotent (sumOp (K := G) (m+2)))
    (hr : AlgHom (singleAlg (piOp w)) (singleAlg qop) read)
    (hφ : AlgHom (singleAlg (sumOp (m+2))) (singleAlg qop) φ)
    (H : RectangularIncidences net D w) (cc : CycleConsistent net D) (linked : InstanceLinked net D)
    (conn : ConnectedIncidences H) (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (r : J) (i : Fin (net r).arity)
    (weaken : ∀ g r, ∃ x : DomainAssignment D, read x = φ g ∧ (∀ s, s ≠ r → (net s).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    let B := {g | ∃ x ∈ tableSolutions net D, read x = φ g}
    B = ∅ ∨ B = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (l : G →+ ZMod p) (c : ZMod p),
      Function.Surjective l ∧ B = {g | l g = c} := by
  classical
  intro B
  by_cases all : B = Set.univ
  · exact Or.inr (Or.inl all)
  obtain ⟨g,miss⟩ := Classical.not_forall.mp (fun each => all (Set.eq_univ_iff_forall.mpr each))
  have crucial := parameter_fibre_crucial (read := read) (φ := φ) miss (weaken g)
  exact parameter_set_of_connected_critical read φ hg hr hφ H cc linked conn cl hw
    (row_witness_of_crucial crucial) r i (fun g => weaken g r)

/-- Full-star prime factors supply an explicit incidence label even when
the instance consists of a single row and has no linked component witness. -/
theorem difference_label {X : StrategyCarrier m} {p : Nat} [Fact p.Prime]
    {f : X → ZMod p} (hom : AlgHom (algebra X) (singleAlg (sumOp (m+2))) f)
    (onto : Function.Surjective f) (hi : Idempotent (sumOp (K := ZMod p) (m+2))) :
    Nonempty (PrimeBridgeLabel (kernelCongruence hom) p) := by
  refine ⟨{ rel := fun x y z => f x - f y = z
            closed := fun x y z h => ?_
            projection := fun x y => ?_
            detects := fun {x y z} e => ?_ }⟩
  · have val (v : Fin (m+2) → X) : f (X.op v) = ∑ j, f (v j) := hom () v
    rw [val x,val y]; change (∑ j, f (x j)) - (∑ j, f (y j)) = ∑ j, z j
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => h i)
  · exact iff_of_true ⟨_,rfl⟩ ((star_pull_iff hom onto (equalityCongruence _) x y).mpr (prime_equality_star p m hi _ _))
  · change f x = f y ↔ z = 0
    rw [← e,sub_eq_zero]

end ZhukCSP.Simplified
