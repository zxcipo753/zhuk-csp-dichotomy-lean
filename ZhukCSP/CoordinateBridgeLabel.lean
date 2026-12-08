import ZhukCSP.Theorem39
import ZhukCSP.FullLinearQuotients
import ZhukCSP.PrimeBridgeRestriction

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m}

/-- Transport the difference of a scalar coordinate across an incidence
bridge. Its right projection is cut down to the least strict extension. -/
def coordinate_bridge_label (c : PrimeSumCoordinate X.op) {θ : Congruence (algebra Y)}
    (F : Bridge (kernelCongruence c.hom) θ) : PrimeBridgeLabel θ c.prime where
  rel a b z := congruenceStar θ a b ∧ ∃ u v, F.rel (u,v) (a,b) ∧ c.label u - c.label v = z
  closed a b z h := by
    choose u v edge diff using fun i => (h i).2
    refine ⟨fun R hr => hr.closed () _ _ (fun i => (h i).1 R hr),X.op u,X.op v,
      F.closed () (fun i => (u i,v i)) (fun i => (a i,b i)) edge,?_⟩
    change c.label (X.op u) - c.label (X.op v) = ∑ j, z j
    rw [show c.label (X.op u) = ∑ i, c.label (u i) from c.hom () u,
      show c.label (X.op v) = ∑ i, c.label (v i) from c.hom () v,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => diff i)
  projection a b := ⟨fun ⟨_,h,_⟩ => h,fun h => by
    obtain ⟨⟨u,v⟩,edge⟩ := h _ F.flip.left_extension
    exact ⟨_,h,u,v,edge,rfl⟩⟩
  detects := by
    rintro a b z ⟨_,u,v,edge,rfl⟩
    exact (F.detects edge).symm.trans sub_eq_zero.symm

/-- Cutting any parent by a nonconstant scalar coordinate is a linear
step for the original global kernel, even inside an intersection of pins. -/
theorem coordinate_parent_step (c : PrimeSumCoordinate X.op) (B : Subalg X) (a : B.elts)
    (other : ∃ d ∈ B.elts, c.label d ≠ c.label a.val) :
    ∃ U : Subalg X, StepAt (.factor .linear) (kernelCongruence c.hom) U B ∧
      ∀ x, x ∈ U.elts ↔ x ∈ B.elts ∧ c.label x=c.label a.val := by
  let _ : Fact c.prime.Prime := ⟨c.primality⟩
  let Q : StrategyCarrier m := ⟨ZMod c.prime,inferInstance,sumOp (m+2),special_wnu_image X.special c.hom c.onto⟩
  let F : Factor X := ⟨Q,c.label,c.hom,c.onto⟩
  have linear : LinearEquality Q := linear_of_prime_presentation c.primality (Equiv.refl _) (fun _ => rfl)
  have star (x y : Q) : congruenceStar (equalityCongruence (algebra Q)) x y :=
    prime_equality_star c.prime m Q.special.1.2.1 x y
  exact ⟨F.fibre B a,F.fibre_step B a ⟨linear.1,linear⟩ (fun x _ y _ => star _ _)
    (linear_star_subalgebra_free linear _ (fun x _ y _ => star _ _)) other,fun _ => Iff.rfl⟩

end ZhukCSP.Simplified
