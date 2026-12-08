import ZhukCSP.JointCornerIteration

namespace ZhukCSP

/-- Counting each variable separately bounds intermediate ranks when several
occurrences of the same old domain undergo different affine projections. -/
noncomputable def variableRank [Fintype V] [Fintype A] (D : Domains V A) : Nat :=
  ∑ v : V, (Fintype.card (Finset A) + 1) ^ (rawDomain D v).card

theorem shapeRank_le_variableRank [Fintype V] [Fintype A] (D : Domains V A) :
    shapeRank (domainShapes D) ≤ variableRank D := by
  classical
  let weight (Q : Finset A) := (Fintype.card (Finset A) + 1) ^ Q.card
  exact Finset.sum_image_le_of_nonneg (s := Finset.univ) (g := rawDomain D) (f := weight) (fun _ _ => Nat.zero_le _)

theorem variableRank_mono [Fintype V] [Fintype A] {D E : Domains V A} (sub : E ⊆ D) :
    variableRank E ≤ variableRank D := by
  apply Finset.sum_le_sum
  intro v _
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Finset.card_le_card (fun _ h => mem_rawDomain.mpr (sub (mem_rawDomain.mp h))))

theorem variableRank_eq_shapeRank [Fintype V] [Fintype A] {D : Domains V A}
    (distinct : Function.Injective (rawDomain D)) : variableRank D = shapeRank (domainShapes D) := by
  classical
  let weight (Q : Finset A) := (Fintype.card (Finset A) + 1) ^ Q.card
  exact (Finset.sum_image (s := Finset.univ) (g := rawDomain D) (f := weight) (fun _ _ _ _ e => distinct e)).symm

namespace StrategyStage

variable {V J L A : Type} [Fintype A] {O I : Set V} [Fintype I] [Fintype O]
    {N : J → Table V A} {U : L → Table V A} {P S : StrategyStage V A m}

/-- When 9.7 is available up to the initial variable-counted interior rank,
all central and PC calls fit, for every projected history. -/
theorem interior_pairs_of_variable_rank {bound}
    (small : variableRank (variableDomains (Subtype.val : I → V) S.domains) < bound) :
    InteriorPairCondition N U O I P S bound := by
  intro T h high
  have sub := (h.projected.toPrefix.inside.onVars (Subtype.val : I → V)).subset
  have le := (shapeRank_le_variableRank _).trans (variableRank_mono sub)
  exact (Nat.not_lt_of_ge high (le.trans_lt small)).elim

/-- With distinct initial interior fibers the ordinary terminal shape rank
already pays for arbitrary private projections, including full projections. -/
theorem interior_pairs_of_distinct {bound}
    (distinct : Function.Injective (rawDomain (variableDomains (Subtype.val : I → V) S.domains)))
    (small : shapeRank (domainShapes (variableDomains (Subtype.val : I → V) S.domains)) < bound) :
    InteriorPairCondition N U O I P S bound :=
  interior_pairs_of_variable_rank ((variableRank_eq_shapeRank distinct).trans_lt small)

end StrategyStage
end ZhukCSP
