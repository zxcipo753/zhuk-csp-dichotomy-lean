import ZhukCSP.Theorem39
import ZhukCSP.SinglePinSeparation

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {D : Domains V A} {net : J → Table V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) (sd : SolutionsSubdirect net D) [∀ v, Nonempty (DomainAt D v)]

/-- A linear row cannot be crucial for any finite mixture of local pins and
PC pins. Each proper pin carries its own original congruence. -/
theorem linear_row_excludes_nonlinear_pins (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (B U : ∀ v, Subalg (domainAlg hw v)) (br : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (steps : ∀ v, U v = B v ∨ ∃ T, (T = .factor .pc ∨ ∃ k, T = .localStep k) ∧ Step T (U v) (B v))
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (B v).elts)
    (miss : ¬ ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (U v).elts)
    (lin : LinearEquality (factorOfCongruence (domainAlg hw ((net r).scope i))
      (rectangularCongruence ((net r).compatible_splitRow i (cl r))
        (splitRow_left_total (one_of_solution_subdirect sd) r i) rect)).target) :
    ¬ ∃ x : DomainAssignment D, (∀ v, x v ∈ (U v).elts) ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values := by
  classical
  have sub (v) : (U v).elts ⊆ (B v).elts :=
    (steps v).elim (fun e => e ▸ Set.Subset.rfl) (fun ⟨_,_,_,s⟩ => s.1.subset)
  apply linear_row_noncrucial_of_single_pin sub r start miss
  intro J z outside old dead weak
  let P v := if v ∈ J then U v else B v
  have mem (x : DomainAssignment D) : x ∈ pickedBox (fun v => (B v).elts) (fun v => (U v).elts) J ↔
      ∀ v, x v ∈ (P v).elts := by
    constructor
    · rintro ⟨bx,ux⟩ v; by_cases j : v ∈ J <;> simp [P,j,bx v,ux]
    · intro h
      refine ⟨fun v => ?_,fun v j => by simpa [P,j] using h v⟩
      by_cases j : v ∈ J
      · exact sub v (by simpa [P,j] using h v)
      · simpa [P,j] using h v
  have root (v) : Strong (P v) (Subalg.full (domainAlg hw v)) := by
    by_cases j : v ∈ J
    · rw [show P v = U v from ite_eq_left j]
      exact (steps v).elim (fun e => e.symm ▸ br v) (fun ⟨_,_,s⟩ => .cons s (br v))
    · simpa [P,j] using br v
  obtain ⟨a,sa,ba⟩ := old
  obtain ⟨b,bb,ub,other,all⟩ := weak
  rcases steps z with eqn | ⟨T,kind,σ,pin⟩
  · exact dead ⟨a,sa,ba,eqn.symm ▸ ba.1 z⟩
  · have pz : P z = B z := ite_eq_right outside
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total (one_of_solution_subdirect sd) r i) rect
    let F := factorOfCongruence (domainAlg hw ((net r).scope i)) θ
    have ker : F.kernel = θ := congruence_ext_rel (factor_kernel_iff (X := domainAlg hw ((net r).scope i)) θ)
    have irr : IrreducibleCongruence θ := ker ▸ F.irreducible_iff.mpr lin.1
    have test := table_pin_incidence hw cl sd r i rect P root z (pz.symm ▸ pin) ⟨a,sa,(mem a).mp ba⟩
      (fun ⟨x,sx,px,ux⟩ => dead ⟨x,sx,(mem x).mpr px,ux⟩)
      ⟨b,(mem b).mp bb,ub,other,all⟩ irr
    rcases kind with rfl | ⟨k,rfl⟩
    · exact (test.2 .pc rfl).1.2 lin
    · exact test.1 k rfl lin

end ZhukCSP.Simplified
