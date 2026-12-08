import ZhukCSP.EssentialCrucialRows
import ZhukCSP.ComponentReduction
import ZhukCSP.CycleAlgebra
import Mathlib.Tactic.FinCases

namespace ZhukCSP.Simplified.DummyProjection

abbrev V := Fin 3
abbrev A := Fin 2
def dom : Domains V A := Finset.univ
abbrev row : Table V A := ⟨3,id,Finset.univ.filter (fun t => t 0=t 1)⟩
def net (_ : Fin 1) := row
noncomputable def core (_ : Fin 1) := row.essentialTable dom

theorem row_mem (t : V → A) : t ∈ row.rows ↔ t 0=t 1 :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩

theorem constant_solution (a : A) : NetworkSolution net dom (fun _ => a) :=
  ⟨fun _ => Finset.mem_univ _,fun _ => (row_mem _).mpr rfl⟩

/-- The third coordinate gives two-step walks that change either endpoint
of the equality. All three variables are linked in the original table. -/
theorem original_linked : InstanceLinked net dom := by
  intro v _ a b _ _
  let side (i : V) := decide (i=2)
  let across : V → V := ![2,2,0]
  have other : ∀ i, side (across i) ≠ side i := by decide
  let z := across v
  let t (i : V) := if side i = side v then b else a
  have valid : row.Valid dom t := ⟨(row_mem _).mpr rfl,fun _ => Finset.mem_univ _,fun _ _ e => congrArg t e⟩
  let p := Walk.step (net := net) 0 v z (.nil v)
  have first : p.Connects dom a a := ⟨fun _ => a,⟨(row_mem _).mpr rfl,fun _ => Finset.mem_univ _,
    fun _ _ _ => rfl⟩,⟨rfl,Finset.mem_univ _⟩,rfl⟩
  exact ⟨Walk.step (net := net) 0 z v p,t,valid,(show t z=a from ite_eq_right (other v)).symm ▸ first,ite_eq_left rfl⟩

theorem no_dummy : ¬ row.essentialColumn dom 2 := by
  rintro ⟨x,inX,y,out,agree⟩
  exact out ((row_mem _).mpr ((congrArg Subtype.val (agree 0 (by decide))).symm.trans
    (((row_mem _).mp inX).trans (congrArg Subtype.val (agree 1 (by decide))))))

theorem zero_essential : row.essentialColumn dom 0 := by
  let x (i : V) : DomainAt dom i := ⟨0,Finset.mem_univ _⟩
  let y (i : V) : DomainAt dom i := ⟨if i=0 then 1 else 0,Finset.mem_univ _⟩
  refine ⟨x,(row_mem _).mpr rfl,y,fun h => ?_,fun i ne => Subtype.ext (by simp [x,y,ne])⟩
  exact (by decide : (1 : A) ≠ 0) ((row_mem _).mp h)

theorem core_constant {s} (valid : (core 0).Valid dom s) (i j) : s i=s j := by
  obtain ⟨t,h,e⟩ := (Table.valid_projectOn row dom _ _ (fun _ => rfl) s).mp valid
  subst s
  have same (k : V) (hk : k ≠ 2) : t k=t 0 := by
    fin_cases k
    · rfl
    · exact ((row_mem _).mp h.1).symm
    · exact (hk rfl).elim
  have used (k) : (row.essentialEnumeration dom k).val ≠ 2 := fun e =>
    no_dummy (e ▸ (row.essentialEnumeration dom k).property)
  exact (same _ (used i)).trans (same _ (used j)).symm

theorem walk_constant {u v} (p : Walk core u v) {a b} (hit : p.Connects dom a b) : a=b := by
  induction p generalizing a b with
  | nil => exact hit.1
  | step r i j p ih =>
    obtain ⟨t,valid,old,rfl⟩ := hit
    exact (ih old).trans (core_constant valid i j)

theorem core_unlinked : ¬ InstanceLinked core dom := by
  intro lk
  let i := (row.essentialEnumeration dom).symm ⟨0,zero_essential⟩
  have pos : (core 0).scope i = 0 := congrArg Subtype.val ((row.essentialEnumeration dom).apply_symm_apply _)
  obtain ⟨p,h⟩ := lk 0 ⟨0,i,pos⟩ 0 1 (Finset.mem_univ _) (Finset.mem_univ _)
  exact (by decide : (0 : A) ≠ 1) (walk_constant p h)

/-- Literal deletion of inessential columns can lose linkedness even on
a cycle-consistent, irreducible, solution-subdirect raw network. -/
theorem linkedness_lost : CycleConsistent net dom ∧ Irreducible net dom ∧ SolutionsSubdirect net dom ∧
    InstanceLinked net dom ∧ ¬ InstanceLinked core dom := by
  have sd : SolutionsSubdirect net dom := fun _ a _ => ⟨fun _ => a,constant_solution a,rfl⟩
  exact ⟨subdirect_cycle_consistent sd,subdirect_irreducible sd,sd,original_linked,core_unlinked⟩

end ZhukCSP.Simplified.DummyProjection
