import ZhukCSP.PairClosure

namespace ZhukCSP

variable [Fintype V] [Fintype A] [Fintype J] [DecidableEq V] [DecidableEq A] (net : J → Table V A)

/-- A pass computes the binary closure and retains its diagonal. It counts the
initial projection, all binary filtering passes and the final diagonal scan. -/
def cyclePass (D : Domains V A) : Domains V A × Nat :=
  let C := pairClose (pairSeed net D)
  (D.filter (fun q => (q,q) ∈ C.1),C.2 + 2)

theorem cyclePass_subset (D) : (cyclePass net D).1 ⊆ D := Finset.filter_subset ..

def cyclePrune (D : Domains V A) : Domains V A × Nat :=
  FiniteDescent.run (cyclePass net) (cyclePass_subset net) D

theorem cyclePass_solution_iff (D) (s : V → A) :
    NetworkSolution net (cyclePass net D).1 s ↔ NetworkSolution net D s := by
  constructor
  · exact fun h => ⟨fun v => cyclePass_subset net _ (h.1 v),h.2⟩
  · intro h
    have incl := pairClose_keeps _ s (pairSeed_solution net h)
    exact ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,incl v v⟩,h.2⟩

theorem cyclePrune_solution_iff (D) (s : V → A) :
    NetworkSolution net (cyclePrune net D).1 s ↔ NetworkSolution net D s := by
  constructor
  · exact fun h => ⟨fun v => FiniteDescent.subset (cyclePass net) (cyclePass_subset net) D (h.1 v),h.2⟩
  · exact FiniteDescent.invariant (cyclePass net) (cyclePass_subset net) (fun T => NetworkSolution net T s)
      (fun T => (cyclePass_solution_iff net T s).mpr) D

theorem cyclePass_fixed_consistent (D) (fixed : (cyclePass net D).1 = D) : CycleConsistent net D := by
  let C := pairClose (pairSeed net D)
  have spec := pairClose_spec (pairSeed net D)
  have diag {v a} (ha : (v,a) ∈ D) : ((v,a),(v,a)) ∈ C.1 :=
    (Finset.mem_filter.mp (show (v,a) ∈ (cyclePass net D).1 from fixed.symm ▸ ha)).2
  constructor
  · rintro ⟨v,a⟩ ha r i ei
    obtain ⟨t,ht,h,_⟩ := (Finset.mem_filter.mp (spec.2.1 (diag ha))).2.2 r i i ei ei
    exact ⟨t,ht,h⟩
  · intro v a ha path
    exact pair_fixed_connects net spec.1 spec.2.1 path (diag ha)

theorem cyclePrune_consistent (D) : CycleConsistent net (cyclePrune net D).1 :=
  cyclePass_fixed_consistent net _ (FiniteDescent.fixed (cyclePass net) (cyclePass_subset net) D)

theorem cyclePrune_idempotent (D) : (cyclePrune net (cyclePrune net D).1).1 = (cyclePrune net D).1 := by
  have fix := FiniteDescent.fixed (cyclePass net) (cyclePass_subset net) D
  let E := (cyclePrune net D).1
  change (FiniteDescent.run (cyclePass net) (cyclePass_subset net) E).1 = E
  change (cyclePass net E).1 = E at fix
  rw [FiniteDescent.run,dite_eq_left fix]

theorem cyclePrune_pass_bound (D) : (cyclePrune net D).2 ≤ (D.card+1)*(D.card^2+3) := by
  apply FiniteDescent.cost_le
  intro T sub
  have card := Finset.card_le_card sub
  have count := (pairClose_spec (pairSeed net T)).2.2
  have bound := (pairSeed_card net T).trans (Nat.pow_le_pow_left card 2)
  change (pairClose (pairSeed net T)).2+2 ≤ _
  omega

theorem cyclePrune_size_bound (D : Domains V A) :
    (cyclePrune net D).2 ≤ (Fintype.card V * Fintype.card A + 1) *
      ((Fintype.card V * Fintype.card A)^2+3) := by
  have card : D.card ≤ Fintype.card V * Fintype.card A := by simpa using D.card_le_univ
  exact (cyclePrune_pass_bound net D).trans (Nat.mul_le_mul (by omega)
    (Nat.add_le_add_right (Nat.pow_le_pow_left card 2) 3))

end ZhukCSP
