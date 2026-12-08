import ZhukCSP.RestrictionPolicy
import ZhukCSP.EquationRecovery

namespace ZhukCSP.AlgorithmExamples

open Search Algorithm

def parity (a : Fin 2) : Table (Fin 3) (Fin 2) :=
  ⟨3,id,Finset.univ.filter (fun t => ∑ i, t i = a)⟩

def labels : FieldChart (Fin 3) (Fin 2) := ⟨2,⟨by decide⟩,fun _ a => a.val⟩

def constantLabels : FieldChart (Fin 3) (Fin 2) := ⟨2,⟨by decide⟩,fun _ _ => 0⟩

theorem parity_satisfied (a : Fin 2) (s : Fin 3 → Fin 2) : (parity a).Satisfied s ↔ ∑ i, s i = a := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- The two incompatible parity equations have identical full binary
projections. The solver must get past cycle pruning to reject them. -/
theorem parity_conflict (catalog : Catalog 3 2) (charts) :
    solve [parity 0,parity 1] catalog charts Finset.univ = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨s,_,h⟩ := sound _ _ _ _ yes
  have zero := (parity_satisfied 0 s).mp (h (0 : Fin 2))
  have one := (parity_satisfied 1 s).mp (h (1 : Fin 2))
  exact (by decide : (0 : Fin 2) ≠ 1) (zero.symm.trans one)

theorem parity_feasible (catalog : Catalog 3 2) (charts) :
    solve [parity 0] catalog charts Finset.univ = true := by
  apply complete
  refine ⟨fun _ => 0,fun _ => Finset.mem_univ _,fun r => ?_⟩
  change Fin 1 at r
  have e : r = (0 : Fin 1) := Subsingleton.elim .. 
  subst r; exact (parity_satisfied 0 _).mpr (by simp)

-- These executable regressions are also named theorems for kernel replay.
section
set_option maxRecDepth 8192

theorem cycle_preserves_parity_conflict : ((cyclePrune (listNetwork [parity 0,parity 1]) Finset.univ).1.card == 6) = true := by decide +kernel

theorem gaussian_rejects_conflict : (labels.attempt [parity 0,parity 1] Finset.univ == some false) = true := by decide +kernel

theorem gaussian_accepts_parity : (labels.attempt [parity 0] Finset.univ == some true) = true := by decide +kernel

theorem constant_chart_declines : (constantLabels.attempt [parity 0] Finset.univ == none) = true := by decide +kernel

theorem gaussian_visits_one_node : ((run [parity 0,parity 1] (fun _ _ => none) [labels] (fun _ _ => false) 7 Finset.univ).nodes == 1) = true := by decide +kernel

theorem search_branches : ((run [parity 0,parity 1] (fun _ _ => none) [] (fun _ _ => false) 7 Finset.univ).forkDepth > 0) = true := by decide +kernel

theorem empty_input_empty_carrier : (solve (n := 0) (d := 0) [] (fun _ _ => none) [] ∅) = true := by decide +kernel

theorem empty_nullary_relation : (!(solve (n := 0) (d := 2) [⟨0,Fin.elim0,∅⟩] (fun _ _ => none) [] ∅)) = true := by decide +kernel

theorem isolated_variable_empty_carrier : (!(solve (n := 1) (d := 0) [] (fun _ _ => none) [] ∅)) = true := by decide +kernel

theorem recovered_ternary_field_equation : ((Gaussian.recoverEquation 3 (fun x : Tuple (ZMod 3) 2 => decide (x 0 + x 1 = 0))
  ![0,1]).dot ![1,2] == (Gaussian.recoverEquation 3 (fun x : Tuple (ZMod 3) 2 => decide (x 0 + x 1 = 0))
  ![0,1]).rhs) = true := by decide +kernel

end

end ZhukCSP.AlgorithmExamples
