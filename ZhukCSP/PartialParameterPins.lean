import ZhukCSP.CoordinateBridgeLabel
import ZhukCSP.LinearQuotientCoordinates

namespace ZhukCSP.Simplified.LinearQuotientChart

variable {X : StrategyCarrier m} (P : LinearQuotientChart X)

def partialBox (a : X) (K : Set P.Index) : Subalg X where
  elts := {b | ∀ i ∈ K, (P.coord i).label b = (P.coord i).label a}
  live := ⟨a,fun _ _ => rfl⟩
  closed := by
    intro s x h i hi
    let c := P.coord i
    exact (c.hom s x).trans ((congrArg (sumOp (m+2)) (funext fun j => h j i hi)).trans
      ((special_wnu_image X.special c.hom c.onto).1.2.1 _))

/-- Intersecting any selection of scalar pins at a common point stays
inside the rooted strong-subalgebra order. -/
theorem partialBox_root [Nonempty X] (a : X) (K : Set P.Index) :
    Strong (P.partialBox a K) (Subalg.full X) := by
  classical
  let _ := P.finite
  have finite (M : Finset P.Index) : Strong (P.partialBox a (M : Set P.Index)) (Subalg.full X) := by
    induction M using Finset.induction_on with
    | empty =>
      have e : P.partialBox a ((∅ : Finset P.Index) : Set _) = Subalg.full X :=
        Subalg.ext (Set.ext (fun _ => ⟨fun _ => trivial,fun _ i hi => (Finset.notMem_empty i hi).elim⟩))
      exact e ▸ Strong.refl _
    | insert i M _ ih =>
      let B := P.partialBox a (M : Set _)
      let Q := P.partialBox a ((insert i M : Finset _) : Set _)
      have pin b : b ∈ Q.elts ↔ b ∈ B.elts ∧ (P.coord i).label b=(P.coord i).label a :=
        ⟨fun h => ⟨fun j hj => h j (Finset.mem_insert_of_mem hj),h i (Finset.mem_insert_self ..)⟩,
          fun ⟨h,e⟩ j hj => (Finset.mem_insert.mp hj).elim (fun u => u ▸ e) (h j)⟩
      by_cases other : ∃ d ∈ B.elts, (P.coord i).label d ≠ (P.coord i).label a
      · obtain ⟨U,st,mem⟩ := coordinate_parent_step (P.coord i) B ⟨a,fun _ _ => rfl⟩ other
        have e : Q=U := Subalg.ext (Set.ext (fun b => (pin b).trans (mem b).symm))
        change Strong Q _
        rw [e]
        exact Strong.cons ⟨_,st⟩ ih
      · have e : Q=B := Subalg.ext (Set.ext (fun b => ⟨fun h => ((pin b).mp h).1,fun h =>
            (pin b).mpr ⟨h,Classical.byContradiction (fun n => other ⟨b,h,n⟩)⟩⟩))
        change Strong Q _
        rw [e]
        exact ih
  exact (Set.Finite.coe_toFinset (Set.toFinite K)) ▸ finite (Set.toFinite K).toFinset

end ZhukCSP.Simplified.LinearQuotientChart
