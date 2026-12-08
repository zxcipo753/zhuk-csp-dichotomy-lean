import ZhukCSP.LinearAndPCBridgeTests
import ZhukCSP.StrongForwardImages

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {B C : Subalg X}

/-- A rigid kernel and an adjacent irreducible kernel coincide as soon as
the second star contains a pair separated by the first. -/
theorem rigid_adjacent_agree {M : Alg S A} {θ φ : Congruence M} (rig : RigidDiagonal θ)
    (irr : IrreducibleCongruence φ) (adj : AdjacentCongruences θ φ)
    (apart : ∃ x y, congruenceStar φ x y ∧ ¬ θ.r x y) : ∀ x y, θ.r x y ↔ φ.r x y := by
  have le := adjacent_le_rigid rig irr adj
  refine fun x y => ⟨fun h => ?_,le x y⟩
  by_contra off
  obtain ⟨u,v,uv,n⟩ := apart
  exact n (uv θ.r {
    closed := θ.compat
    stable := fun a b r => θ.trans (θ.symm (le _ _ a)) (θ.trans r (le _ _ b))
    contains := le
    strict := ⟨x,y,h,off⟩ })

/-- Recover the global irreducibility and star bound directly for the tag
recorded by a dividing step, independently of its chosen quotient map. -/
theorem dividing_tag_star {t σ} (st : StepAt (.factor t) σ C B) :
    IrreducibleCongruence σ ∧ ∀ x ∈ B.elts, ∀ y ∈ B.elts, congruenceStar σ x y := by
  obtain ⟨_,F,k,ty,star,_⟩ := st
  have eqn : σ = F.kernel := by
    obtain ⟨s,_⟩ := σ; cases Setoid.ext (s := s) (t := F.kernel.toSetoid) k; rfl
  exact eqn.symm ▸ (show IrreducibleCongruence F.kernel ∧ ∀ x ∈ B.elts, ∀ y ∈ B.elts, congruenceStar F.kernel x y from
    ⟨F.irreducible_iff.mpr ty.1,fun x hx y hy => (F.star_iff x y).mpr (star x hx y hy)⟩)

/-- The forward factorization of a rigid dividing pin preserves its exact
type. The branch with a proper image on an S-free parent uses the original
factor through the quotient map. -/
theorem rigid_pin_forward [Nonempty X] {f : X → Y} (hom : X.Hom Y f) (onto : Function.Surjective f)
    (base : Strong B (Subalg.full X)) {t σ} (st : StepAt (.factor t) σ C B) (rig : RigidDiagonal σ) :
    C.image hom = B.image hom ∨ Step (.localStep .strong) (C.image hom) (B.image hom) ∨
      Step (.factor t) (C.image hom) (B.image hom) := by
  classical
  obtain ⟨proper,F,k,ty,star,free,q,cls⟩ := st
  have kEq : σ = F.kernel := by
    obtain ⟨s,_⟩ := σ; cases Setoid.ext (s := s) (t := F.kernel.toSetoid) k; rfl
  by_cases pairs : LabelPairs (kernelCongruence hom).r B F
  · exact (linked_fibre_image hom F free q cls pairs).imp_right Or.inl
  obtain ⟨G,step,adj,_⟩ := nonlinked_fibre_image base hom onto F free star cls proper pairs
  have irr := (irreducible_pull_iff hom onto G.kernel).mpr (dividing_tag_star step).1
  have le := adjacent_le_rigid (kEq ▸ rig) irr adj
  exact Or.inr (Or.inr (factor_step_image hom onto (σ := σ) ⟨proper,F,k,ty,star,free,q,cls⟩
    (fun a b e => (k a b).mpr (le _ _ (show G.map (f a) = G.map (f b) from congrArg G.map e)))))

/-- In particular this applies to a polynomially complete ambient quotient,
even if the chosen parent in the source algebra is proper. -/
theorem polynomial_factor_forward [Nonempty X] {f : X → Y} (hom : X.Hom Y f) (onto : Function.Surjective f)
    (base : Strong B (Subalg.full X)) (F : Factor X) (pc : PolynomiallyComplete (algebra F.target))
    {t} (st : StepAt (.factor t) F.kernel C B) :
    C.image hom = B.image hom ∨ Step (.localStep .strong) (C.image hom) (B.image hom) ∨
      Step (.factor t) (C.image hom) (B.image hom) :=
  rigid_pin_forward hom onto base st (F.rigid_pull (pc_rigid_diagonal pc))

end ZhukCSP.Simplified

