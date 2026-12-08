import ZhukCSP.PolynomialCutFactors

namespace ZhukCSP.Algorithm

open Search Simplified

variable {qs : Input n d} {w : Fin n → Op (Fin d) (k+2)}

/-- The mixed-factor implication isolated for the earlier relational priority.
The geometric-priority restriction contract also implies it. -/
def MixedCenterPCCuts (qs : Input n d) (w : Fin n → Op (Fin d) (k+2)) : Prop :=
  ∀ D c (h : CutPremises qs D c w .pc)
    (F : Factor (domainAlg (cutStage h).special c.var)) [Nontrivial F.target] (b : F.target),
    PolynomiallyComplete (algebra F.target) → BinaryFree (algebra F.target) → CenterFree F.target.op →
    2 < Fintype.card F.target → (∀ a, a.val ∈ c.keep ↔ F.map a=b) →
    (∃ U : Set F.target, Central (algebra F.target) U ∧ U.Nonempty ∧ U ≠ Set.univ) →
    ¬ Central (algebra F.target) {b} → Sat qs D → Sat qs (side D c true)

/-- Compatibility with the mixed-factor formulation of the restriction contract. -/
theorem restriction_laws_iff_mixed_pc : RestrictionLaws qs w ↔ MixedCenterPCCuts qs w := by
  constructor
  · intro law D c h _ _ _ _ _ _ _ _ _ _
    exact law.pc D c h
  · exact fun _ => geometric_restriction_laws qs

end ZhukCSP.Algorithm
