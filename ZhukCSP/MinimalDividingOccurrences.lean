import ZhukCSP.NonlinearRowTypes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {D : Domains V A} {net : J → Table V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) (sd : SolutionsSubdirect net D) [∀ v, Nonempty (DomainAt D v)]

/-- In the all-linear family of 41, choose a minimal set of copies of the
dividing pin that kills the solutions. Every member, chosen last, gives a
bridge to the same selected occurrence. The diagonal tests unrestricted
solutions even when the minimal set has more than one member. -/
theorem minimal_dividing_occurrences [DecidableEq V] (r : J) (i : Fin (net r).arity)
    (rect : RectangularAt ((net r).splitRow D i))
    (B U : ∀ v, Subalg (domainAlg hw v)) (br : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v)))
    (t : DividingType) (σ : ∀ v, Congruence (singleAlg (w v)))
    (pins : ∀ v, U v = B v ∨ StepAt (.factor t) (σ v) (U v) (B v))
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (B v).elts)
    (miss : ¬ ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ (U v).elts)
    (weak : ∃ x : DomainAssignment D, (∀ v, x v ∈ (U v).elts) ∧
      (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total (one_of_solution_subdirect sd) r i) rect
    IrreducibleCongruence θ → ∃ M : Finset V, M.Nonempty ∧
      (¬ ∃ x ∈ tableSolutions net D, x ∈ pickedBox (fun v => (B v).elts) (fun v => (U v).elts) M) ∧
      ∀ z ∈ M, (∃ x ∈ tableSolutions net D, x ∈ pickedBox (fun v => (B v).elts) (fun v => (U v).elts) (M.erase z)) ∧
        StepAt (.factor t) (σ z) (U z) (B z) ∧ t.matches (factorOfCongruence (domainAlg hw ((net r).scope i)) θ).target ∧
        ∃ H : Bridge (σ z) θ, ∀ x ∈ tableSolutions net D, H.rel (x z,x z) (x ((net r).scope i),x ((net r).scope i)) := by
  classical
  intro θ irred
  let fails (M : Finset V) := ¬ ∃ x ∈ tableSolutions net D, x ∈ pickedBox (fun v => (B v).elts) (fun v => (U v).elts) M
  have top : fails Finset.univ := fun ⟨x,sx,_,ux⟩ => miss ⟨x,sx,fun v => ux v (Finset.mem_univ _)⟩
  obtain ⟨M,_,small⟩ := Finite.exists_le_minimal top
  have ne : M.Nonempty := by
    obtain ⟨a,sa,ba⟩ := start
    by_contra! h
    exact small.1 ⟨a,sa,ba,fun v hv => (Finset.notMem_empty v (h ▸ hv)).elim⟩
  refine ⟨M,ne,small.1,?_⟩
  intro z hz
  have old : ¬ fails (M.erase z) := fun h => (Finset.notMem_erase z M) (small.2 h (Finset.erase_subset ..) hz)
  obtain ⟨a,sa,ba,ua⟩ := Classical.not_not.mp old
  have kill (x) (sx : x ∈ tableSolutions net D) (bx : ∀ v, x v ∈ (B v).elts)
      (ux : ∀ v ∈ M.erase z, x v ∈ (U v).elts) (az : x z ∈ (U z).elts) : False :=
    small.1 ⟨x,sx,bx,fun v hv => if e : v=z then e.symm ▸ az else ux v (Finset.mem_erase.mpr ⟨e,hv⟩)⟩
  obtain same | step := pins z
  · exact (kill a sa ba ua (same.symm ▸ ba z)).elim
  let P v := if v ∈ M.erase z then U v else B v
  have pz : P z = B z := ite_eq_right (Finset.notMem_erase z M)
  have strong v : Strong (P v) (Subalg.full (domainAlg hw v)) := by
    by_cases h : v ∈ M.erase z
    · rw [show P v = U v from ite_eq_left h]
      exact (pins v).elim (fun e => e.symm ▸ br v) (fun s => .cons ⟨_,s⟩ (br v))
    · exact (show P v = B v from ite_eq_right h).symm ▸ br v
  have sub v : (U v).elts ⊆ (B v).elts := (pins v).elim (fun e => e ▸ Set.Subset.rfl) (fun s => s.1.subset)
  have mem (x : DomainAssignment D) : (∀ v, x v ∈ (P v).elts) ↔
      (∀ v, x v ∈ (B v).elts) ∧ ∀ v ∈ M.erase z, x v ∈ (U v).elts := by
    constructor
    · intro h
      refine ⟨fun v => ?_,fun v hv => (show P v = U v from ite_eq_left hv) ▸ h v⟩
      by_cases hv : v ∈ M.erase z
      · exact sub v ((show P v = U v from ite_eq_left hv) ▸ h v)
      · exact (show P v = B v from ite_eq_right hv) ▸ h v
    · rintro ⟨b,u⟩ v; by_cases h : v ∈ M.erase z
      · exact (show P v = U v from ite_eq_left h).symm ▸ u v h
      · exact (show P v = B v from ite_eq_right h).symm ▸ b v
  obtain ⟨x,ux,other,cov⟩ := weak
  have result := table_pin_incidence hw cl sd r i rect P strong z (pz.symm ▸ step)
    ⟨a,sa,(mem a).mpr ⟨ba,ua⟩⟩ (fun ⟨y,sy,py,zy⟩ => kill y sy ((mem y).mp py).1 ((mem y).mp py).2 zy)
    ⟨x,(mem x).mpr ⟨fun v => sub v (ux v),fun v _ => ux v⟩,ux z,other,cov⟩ irred
  exact ⟨⟨a,sa,ba,ua⟩,step,result.2 t rfl⟩

end ZhukCSP.Simplified
