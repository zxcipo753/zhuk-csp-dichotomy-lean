import ZhukCSP.TableOccurrenceSplit

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {D : Domains V A} {net : J → Table V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) (sd : SolutionsSubdirect net D)

include sd in
omit [Fintype V] [Fintype A] in
theorem one_of_solution_subdirect : OneConsistent net D := by
  rintro ⟨v,a⟩ va r i e
  obtain ⟨s,sol,atv⟩ := sd v a va
  exact ⟨s ∘ (net r).scope,⟨sol.2 r,fun j => sol.1 _,fun _ _ h => congrArg s h⟩,
    (congrArg s e).trans atv⟩

variable [∀ v, Nonempty (DomainAt D v)]

/-- The incidence test before specializing its type. Each solution in the
whole unreduced instance contributes its two values to the bridge diagonal. -/
theorem table_pin_incidence (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (B : ∀ v, Subalg (domainAlg hw v)) (root : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (z : V) {U : Subalg (domainAlg hw z)} {T ξ} (pin : StepAt T ξ U (B z))
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (B v).elts)
    (miss : ¬ ∃ x ∈ tableSolutions net D, (∀ v, x v ∈ (B v).elts) ∧ x z ∈ U.elts)
    (weak : ∃ x : DomainAssignment D, (∀ v, x v ∈ (B v).elts) ∧ x z ∈ U.elts ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total (one_of_solution_subdirect sd) r i) rect
    let Q := (factorOfCongruence (domainAlg hw ((net r).scope i)) θ).target
    IrreducibleCongruence θ →
    (∀ k, T = .localStep k → ¬ LinearEquality Q) ∧ ∀ t, T = .factor t → t.matches Q ∧
      ∃ H : Bridge ξ θ, ∀ x ∈ tableSolutions net D, H.rel (x z,x z) (x ((net r).scope i),x ((net r).scope i)) := by
  let _ : Nonempty V := ⟨z⟩
  intro θ Q irr
  let F := factorOfCongruence (domainAlg hw ((net r).scope i)) θ
  let S := tableOccurrenceSplit hw cl r i (one_of_solution_subdirect sd) sd rect irr
  obtain ⟨a,sa,ba⟩ := start
  obtain ⟨b,bb,ub,others,all⟩ := weak
  obtain ⟨v,hv⟩ := splitStarRows_of_weakening cl r i (one_of_solution_subdirect sd) rect irr b others all
  have kill : ¬ ∃ o, S.inside B (S.embed o) ∧ S.coord z (S.embed o) ∈ U.elts := by
    rintro ⟨o,bo,uo⟩
    exact miss ⟨o.val,o.property,bo,uo⟩
  have out := S.pin_incidence B root z pin ⟨⟨a,sa⟩,ba⟩ kill ⟨⟨(b,v),hv⟩,bb,ub⟩
  have ker : F.kernel = θ := congruence_ext_rel (factor_kernel_iff (X := domainAlg hw ((net r).scope i)) θ)
  refine ⟨out.1,fun t tt => ?_⟩
  obtain ⟨ty,H,diag⟩ := out.2 t tt
  have bridge : ∃ H : Bridge ξ F.kernel, ∀ x ∈ tableSolutions net D,
      H.rel (x z,x z) (x ((net r).scope i),x ((net r).scope i)) :=
    ⟨H,fun x hx => diag ⟨x,hx⟩⟩
  exact ⟨ty,ker ▸ bridge⟩

/-- Lemma 39, with the printed exclusion of local pins for a PC row.
The result applies separately to every occurrence of the typed constraint. -/
theorem zhuk_39 (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (B : ∀ v, Subalg (domainAlg hw v)) (root : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (z : V) {U : Subalg (domainAlg hw z)} {T ξ} (pin : StepAt T ξ U (B z)) (specified : T ≠ .factor .dividing)
    {t : DividingType} (typed : t ≠ .dividing) (pc : t = .pc → ∃ s, T = .factor s)
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (B v).elts)
    (miss : ¬ ∃ x ∈ tableSolutions net D, (∀ v, x v ∈ (B v).elts) ∧ x z ∈ U.elts)
    (weak : ∃ x : DomainAssignment D, (∀ v, x v ∈ (B v).elts) ∧ x z ∈ U.elts ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total (one_of_solution_subdirect sd) r i) rect
    let F := factorOfCongruence (domainAlg hw ((net r).scope i)) θ
    t.matches F.target → T = .factor t ∧ ∃ H : Bridge ξ θ, ∀ x ∈ tableSolutions net D,
      H.rel (x z,x z) (x ((net r).scope i),x ((net r).scope i)) := by
  intro θ F row
  have ker : F.kernel = θ := congruence_ext_rel (factor_kernel_iff (X := domainAlg hw ((net r).scope i)) θ)
  have irr : IrreducibleCongruence θ := ker ▸ F.irreducible_iff.mpr row.1
  have test := table_pin_incidence hw cl sd r i rect B root z pin start miss weak irr
  cases T with
  | localStep k =>
    cases t with
    | dividing => exact (typed rfl).elim
    | linear => exact (test.1 k rfl row.2).elim
    | pc => obtain ⟨_,h⟩ := pc rfl; cases h
  | factor s =>
    obtain ⟨st,H⟩ := test.2 s rfl
    refine ⟨congrArg StrongType.factor ?_,H⟩
    cases t <;> cases s <;> first | rfl | exact (typed rfl).elim | exact (specified rfl).elim | exact (row.2 st.2).elim | exact (st.2 row.2).elim

end ZhukCSP.Simplified
