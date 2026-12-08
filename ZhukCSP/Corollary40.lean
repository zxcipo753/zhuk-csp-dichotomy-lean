import ZhukCSP.NonlinearRowTypes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {D : Domains V A} {net : J → Table V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) (sd : SolutionsSubdirect net D) [∀ v, Nonempty (DomainAt D v)]

/-- Corollary 40. At an infeasible child box a linear constraint has no
all-weaker witness. Even different coordinates may use different BA, central
or S restrictions, subject to a solution in their common parent. -/
theorem zhuk_40 (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (B U : ∀ v, Subalg (domainAlg hw v)) (br : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (steps : ∀ v, U v = B v ∨ ∃ k, Step (.localStep k) (U v) (B v))
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (B v).elts)
    (miss : ¬ ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (U v).elts)
    (lin : LinearEquality (factorOfCongruence (domainAlg hw ((net r).scope i))
      (rectangularCongruence ((net r).compatible_splitRow i (cl r))
        (splitRow_left_total (one_of_solution_subdirect sd) r i) rect)).target) :
    ¬ ∃ x : DomainAssignment D, (∀ v, x v ∈ (U v).elts) ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values :=
  linear_row_excludes_nonlinear_pins hw cl sd r i rect B U br
    (fun v => (steps v).imp_right (fun ⟨k,pin⟩ => ⟨.localStep k,Or.inr ⟨k,rfl⟩,pin⟩)) start miss lin

end ZhukCSP.Simplified
