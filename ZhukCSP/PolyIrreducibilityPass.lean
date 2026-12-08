import ZhukCSP.PolyIrreducibility

namespace ZhukCSP.PolyIrreducibility

open Search PolyProjection

abbrev Subsolver (n d : Nat) := Input n d → State n d → Bool

def filterPins (sub : Subsolver n d) (qs : Input n d) (D : State n d) : State n d :=
  let R := pairs qs D
  D.filter (fun z => sub (qs.map (fun q => project q D (keep R D z.1))) (queryDom R D z.1 z.2))

def pass (sub : Subsolver n d) (qs : Input n d) (D : State n d) : State n d × Nat :=
  let (E,t) := cyclePrune (listNetwork qs) D
  if ∀ v, ∃ a, (v,a) ∈ E then (filterPins sub qs E,t+E.card) else (∅,t)

theorem pass_subset (sub : Subsolver n d) (qs : Input n d) (D : State n d) :
    (pass sub qs D).1 ⊆ D := by
  unfold pass; dsimp only; split
  · exact (Finset.filter_subset ..).trans (FiniteDescent.subset (cyclePass _) (cyclePass_subset _) D)
  · exact Finset.empty_subset _

def run (sub : Subsolver n d) (qs : Input n d) (D : State n d) :=
  FiniteDescent.run (pass sub qs) (pass_subset sub qs) D

def PinCorrect (sub : Subsolver n d) (qs : Input n d) := ∀ (E : State n d) u a, (u,a) ∈ E →
  let Q := query qs E u
  let F := queryDom (pairs qs E) E u a
  sub Q F = true ↔ Sat Q F

theorem run_solution_iff {sub : Subsolver n d} {qs : Input n d} (correct : PinCorrect sub qs)
    (D : State n d) (s) :
    NetworkSolution (listNetwork qs) (run sub qs D).1 s ↔ NetworkSolution (listNetwork qs) D s := by
  constructor
  · intro h; exact ⟨fun v => FiniteDescent.subset _ (pass_subset sub qs) D (h.1 v),h.2⟩
  · apply FiniteDescent.invariant _ (pass_subset sub qs) (fun X => NetworkSolution (listNetwork qs) X s) _ D
    intro X hs
    have hy := (cyclePrune_solution_iff _ X s).mpr hs
    unfold pass; dsimp only
    rw [ite_eq_left (show ∀ v, ∃ a, (v,a) ∈ (cyclePrune (listNetwork qs) X).1 from
      fun v => ⟨_,hy.1 v⟩)]
    exact ⟨fun v => Finset.mem_filter.mpr ⟨hy.1 v,(correct _ _ _ (hy.1 v)).mpr (query_original hy v)⟩,hy.2⟩

theorem run_irreducible {sub : Subsolver n d} {qs : Input n d} (correct : PinCorrect sub qs)
    (D : State n d) : Irreducible (listNetwork qs) (run sub qs D).1 := by
  let X := (run sub qs D).1
  let E := (cyclePrune (listNetwork qs) X).1
  have fix : (pass sub qs X).1 = X := FiniteDescent.fixed _ (pass_subset sub qs) D
  have le : E ⊆ X := FiniteDescent.subset _ (cyclePass_subset _) X
  unfold pass at fix; dsimp only at fix
  split at fix
  next live =>
    have eqn : X = E := Finset.Subset.antisymm (fix ▸ Finset.filter_subset ..) le
    change Irreducible _ X
    rw [eqn]
    apply passed_irreducible qs E (cyclePrune_consistent ..).1 live
    intro u a ha
    apply (correct E u a ha).mp
    have same : filterPins sub qs E = E := fix.trans eqn
    exact (Finset.mem_filter.mp (show (u,a) ∈ filterPins sub qs E from
      same.ge ha)).2
  next =>
    change Irreducible _ X
    rw [← fix]
    rintro W L _ _ child F ⟨f,dom,_⟩
    exact Or.inr (Or.inl (fun v _ a _ ha _ => (Finset.notMem_empty _ ((dom v a).mp ha)).elim))

/-- The counter charges one unit per recursive pin test and one per cycle
closure pass. The costs of the called solvers are accounted for separately. -/
theorem run_pass_bound (sub : Subsolver n d) (qs : Input n d) (D : State n d) :
    (run sub qs D).2 ≤ (n*d+1) * ((n*d+1)*((n*d)^2+3)+n*d) := by
  have lim (X : State n d) : X.card ≤ n*d := by simpa using X.card_le_univ
  apply le_trans (FiniteDescent.cost_le _ (pass_subset sub qs) D _ ?_)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (lim D) 1))
  intro X _
  have cost := cyclePrune_size_bound (listNetwork qs) X
  simp only [Fintype.card_fin] at cost
  have q := lim (cyclePrune (listNetwork qs) X).1
  unfold pass; dsimp only; split <;> omega

end ZhukCSP.PolyIrreducibility
