import ZhukCSP.AdjacentDividingTypes
import ZhukCSP.FullStarLinearity
import ZhukCSP.SumAbsorption

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- A compatible group-difference chart makes the special WNU the group
sum. In particular no proper nonempty subset absorbs the algebra. -/
theorem bridge_chart_absorption {R : X → X → X → X → Prop} (G : BridgeGroupChart X R)
    (cl : ∀ a b c d, (∀ j, R (a j) (b j) (c j) (d j)) → R (X.op a) (X.op b) (X.op c) (X.op d))
    {U : Set X} (ne : U.Nonempty) (abs : Absorbing (algebra X) U Set.univ) : U = Set.univ := by
  let _ := G.group
  let e : X ≃ X := Equiv.refl _
  have add := sum_of_invariant_difference e (fun a b c d h => (G.difference ..).mp
    (cl a b c d (fun j => (G.difference ..).mpr (h j))))
  have law : X.op = sumOp (K := X) (m+2) := funext add
  have idem : Idempotent (sumOp (K := X) (m+2)) := law ▸ X.special.1.2.1
  exact sum_absorber_full idem (law ▸ abs) ne

/-- Lemma 86(2), strengthened to every subalgebra inside one star block.
The proof uses the normalized common-witness square and also applies to
the proper subalgebra appearing in Case 1 of Lemma 39. -/
theorem linear_star_subalgebra_free (lin : LinearEquality X) (B : Subalg X)
    (bound : ∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar (equalityCongruence (algebra X)) a b) : BACFree B.alg := by
  obtain ⟨H,diag⟩ := linear_star_bridge lin
  let F := restrict_diagonal_bridge H lin.1 B (fun a b => (diag _ _).mpr (bound _ a.property _ b.property))
  let _ : Fintype B.alg := B.alg.finite
  let _ : Nonempty B.alg := B.live.to_subtype
  obtain ⟨G⟩ := normalized_bridge_group B.alg.special F (fun a b => bound _ a.property _ b.property)
  exact ⟨fun U ba ne => bridge_chart_absorption G F.closed ne ⟨2,ba⟩,
    fun U cen ne => bridge_chart_absorption G F.closed ne cen.absorbs⟩

end ZhukCSP.Simplified

