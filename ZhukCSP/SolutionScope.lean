import ZhukCSP.MinimalProjections
import ZhukCSP.ConstraintCovers

namespace ZhukCSP

noncomputable def allVarScope [Fintype V] (A : Type) : Table V A :=
  ⟨Fintype.card V,(Fintype.equivFin V).symm,∅⟩

noncomputable def solutionTable [Fintype V] [Fintype A] (net : J → Table V A) (D : Domains V A) : Table V A :=
  (allVarScope (V := V) A).onScope (Set.range fun x : tableSolutions net D => (allVarScope A).view x.val)

theorem solutionTable_compatible [Fintype V] [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w) : (solutionTable net D).CompatibleOn D w := by
  apply Table.compatible_onScope
  intro s z hz
  choose x eqn using hz
  let y : tableSolutions net D := ⟨piOp w (fun k => (x k).val),tableSolutions_closed cl s _ (fun k => (x k).property)⟩
  exact ⟨y,funext (fun i => congrArg (w _) (funext (fun k => congrFun (eqn k) i)))⟩

theorem solutionTable_of_solution [Fintype V] [Fintype A] {net : J → Table V A} {D : Domains V A} {s : V → A}
    (hs : NetworkSolution net D s) : (solutionTable net D).Satisfied s := by
  let x : tableSolutions net D := ⟨fun v => ⟨s v,hs.1 v⟩,hs.2⟩
  exact ((allVarScope A).mem_onScope _ ((allVarScope A).view x.val)).mpr ⟨x,rfl⟩

/-- One-consistency for the single all-variable table is exactly what is
needed to obtain a solution of the old network through each retained value. -/
theorem solutionTable_subdirect [Fintype V] [Fintype A] {net : J → Table V A} {D F : Domains V A}
    (le : F ⊆ D) (oc : OneConsistent (fun _ : Unit => solutionTable net D) F) : SolutionsSubdirect net F := by
  classical
  let e := Fintype.equivFin V
  intro v a ha
  obtain ⟨z,hz,hv⟩ := oc _ ha () (e v) (e.symm_apply_apply v)
  let y : (allVarScope A).Local D := fun i => ⟨z i,le (hz.2.1 i)⟩
  obtain ⟨x,eqn⟩ := ((allVarScope A).mem_onScope _ y).mp hz.1
  have val (i) : x.val.values (e.symm i) = z i := congrArg Subtype.val (congrFun eqn i)
  have every (u) : x.val.values u = z (e u) := by simpa only [e.symm_apply_apply] using val (e u)
  refine ⟨x.val.values,⟨fun u => ?_,x.property⟩,(every v).trans hv⟩
  rw [every]
  have h : (e.symm (e u),z (e u)) ∈ F := hz.2.1 (e u)
  simpa only [e.symm_apply_apply] using h

/-- Choose a minimal central reduction while preserving subdirectness of
solutions. The auxiliary all-variable table is used only for existence. -/
theorem subdirect_minimal_center [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v)) (sd : SolutionsSubdirect net D)
    (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)} (ne : B.Nonempty) (hc : IsCentral (w u) B) :
    ∃ F ⊆ D, SolutionsSubdirect net F ∧ (∀ v, ∃ a, (v,a) ∈ F) ∧ domainFiber D F u ⊆ B ∧
      ∀ v, Minimal (fun U : Set (DomainAt D v) => U.Nonempty ∧ IsCentral (w v) U) (domainFiber D F v) := by
  let network := fun _ : Unit => solutionTable net D
  have dir : SolutionsSubdirect network D := by
    intro v a ha; obtain ⟨s,hs,e⟩ := sd v a ha
    exact ⟨s,⟨hs.1,fun _ => solutionTable_of_solution hs⟩,e⟩
  obtain ⟨F,red,sub,minimal⟩ := minimal_strategy_in_center (subdirect_cycle_consistent dir)
    (fun _ => solutionTable_compatible cl) hw inh ne hc
  exact ⟨F,red.subset,solutionTable_subdirect red.subset red.one,red.inhabited,sub,minimal⟩

end ZhukCSP
