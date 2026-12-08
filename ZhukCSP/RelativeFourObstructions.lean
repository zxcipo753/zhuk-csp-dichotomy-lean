import ZhukCSP.AdjacentDividingTypes
import ZhukCSP.RelativePCObstructions

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X : StrategyCarrier m} [Nonempty X] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i} {B U : ∀ i, Subalg (Y i)}
    {T : I → StrongType} {σ : ∀ i, Congruence (algebra (Y i))}

/-- Corollary 22 on arbitrary relative strong parents. In the PC case the
bijection is an algebra isomorphism and its graph is exactly the joint image
of the original rows. The linear bridges have exactly the required diagonals. -/
theorem relative_four_obstructions (two : 2 ≤ Fintype.card I)
    (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i))
    (specified : ∀ i, T i ≠ .factor .dividing)
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts) :
    let F i := factorOfCongruence (Y i) (σ i)
    (∀ i, T i = .localStep .ba) ∨ (Fintype.card I = 2 ∧ ∀ i, T i = .localStep .central) ∨
    ((∀ i, T i = .factor .linear) ∧ ∀ i j, CoordinateBridge i j f σ) ∨
    (Fintype.card I = 2 ∧ (∀ i, T i = .factor .pc) ∧ ∀ i j,
      ∃ e : (F i).target ≃ (F j).target, (F i).target.Hom (F j).target e ∧
        ∀ a b, e a = b ↔ ∃ x, (F i).map (f i x) = a ∧ (F j).map (f j x) = b) := by
  classical
  intro F
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases relative_obstruction_types two hom onto base edge miss deleted with ba | cen | ⟨factors,bridges⟩
  · exact Or.inl ba
  · exact Or.inr (Or.inl cen)
  choose t ht using factors
  have steps (i) : StepAt (.factor (t i)) (F i).kernel (U i) (B i) := by
    have eqn : (F i).kernel = σ i := congruence_ext_rel (factor_kernel_iff (σ i))
    rw [eqn,← ht i]; exact edge i
  have ty (i) := (F i).step_matches (steps i)
  have typed (i) : t i = .linear ∨ t i = .pc := by
    cases h : t i with
    | dividing => exact (specified i ((ht i).trans (congrArg StrongType.factor h))).elim
    | linear => exact Or.inl rfl
    | pc => exact Or.inr rfl
  refine Or.inr (Or.inr ?_)
  by_cases pc : ∃ i, t i = .pc
  · obtain ⟨k,hk⟩ := pc
    have pk : DividingType.pc.matches (F k).target := hk ▸ ty k
    have rig := Classical.byContradiction (fun nr => pk.2 ((linear_iff_nonrigid pk.1).mpr nr))
    obtain ⟨card,graphs⟩ := rigid_obstruction_graph two hom onto base steps miss deleted k rig
    refine Or.inr ⟨card,fun i => ?_,fun i j => ?_⟩
    · rcases typed i with l | p
      · have lt : DividingType.linear.matches (F i).target := l ▸ ty i
        exact ((graphs i).1 lt.2).elim
      · exact (ht i).trans (congrArg StrongType.factor p)
    · have ri := Classical.byContradiction (fun nr => (graphs i).1 ((linear_iff_nonrigid (ty i).1).mpr nr))
      exact ((rigid_obstruction_graph two hom onto base steps miss deleted i ri).2 j).2
  · exact Or.inl ⟨fun i => (ht i).trans (congrArg StrongType.factor ((typed i).resolve_right (fun e => pc ⟨i,e⟩))),bridges⟩

end ZhukCSP.Simplified

