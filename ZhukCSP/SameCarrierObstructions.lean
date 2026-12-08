import ZhukCSP.RelativeFourObstructions

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X : StrategyCarrier m} [Nonempty X] {B U : I → Subalg X}
    {T : I → StrongType} {σ : I → Congruence (algebra X)}

/-- Theorem 21. For a family on one carrier the quotient graph in the
PC alternative identifies the two ambient congruences. The diagonal in
the linear alternative is the relational composition of the two tags. -/
theorem same_carrier_four_obstructions (two : 2 ≤ Fintype.card I) (base : ∀ i, Strong (B i) (Subalg.full X))
    (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i)) (specified : ∀ i, T i ≠ .factor .dividing)
    (miss : ¬ ∃ x, ∀ i, x ∈ (U i).elts) (deleted : ∀ k, ∃ x, x ∈ (B k).elts ∧ ∀ i, i ≠ k → x ∈ (U i).elts) :
    (∀ i, T i = .localStep .ba) ∨ (Fintype.card I = 2 ∧ ∀ i, T i = .localStep .central) ∨
    ((∀ i, T i = .factor .linear) ∧ ∀ i j, ∃ H : Bridge (σ i) (σ j),
      ∀ a b, H.rel (a,a) (b,b) ↔ ∃ z, (σ i).r a z ∧ (σ j).r z b) ∨
    (Fintype.card I = 2 ∧ (∀ i, T i = .factor .pc) ∧ ∀ i j, σ i = σ j) := by
  have h : X.Hom X id := fun _ _ => rfl
  rcases relative_four_obstructions (f := fun _ : I => id) two (fun _ => h) (fun _ => Function.surjective_id)
    base edge specified miss deleted with ba | cen | lin | ⟨card,pc,graphs⟩
  · exact Or.inl ba
  · exact Or.inr (Or.inl cen)
  · exact Or.inr (Or.inr (Or.inl lin))
  refine Or.inr (Or.inr (Or.inr ⟨card,pc,fun i j => ?_⟩))
  let F := factorOfCongruence X (σ i); let G := factorOfCongruence X (σ j)
  obtain ⟨e,_,graph⟩ := graphs i j
  have square (x : X) : e (F.map x) = G.map x := (graph _ _).mpr ⟨x,rfl,rfl⟩
  apply congruence_ext_rel
  intro a b
  rw [← factor_kernel_iff (σ i),← factor_kernel_iff (σ j)]
  change (F.map a = F.map b) ↔ (G.map a = G.map b)
  rw [← square,← square,e.injective.eq_iff]

end ZhukCSP.Simplified

