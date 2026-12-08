import ZhukCSP.RelativeCentralTreePins
import ZhukCSP.TreeReductionSteps

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- Lemma 37 for BA and C in a one-consistent mixed strong parent of a
cycle-consistent instance. Every resulting fibre has the specified original
type in its parent algebra, and the selected coordinate lies inside the pin. -/
theorem relative_local_pin_extension (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (one : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    {u} {C : Subalg (domainAlg hw u)} {t : LocalType} (kind : t = .ba ∨ t = .central)
    (pin : Step (.localStep t) C (B u)) :
    ∃ F, F ⊆ boxDomains D (fun v => (B v).elts) ∧ OneConsistent net F ∧ (∀ v, ∃ a, (v,a) ∈ F) ∧
      (∀ v, t.block (B v).alg {x | (v,x.val.val) ∈ F}) ∧ domainFiber D F u ⊆ C.elts := by
  classical
  let E := boxDomains D (fun v => (B v).elts)
  have le : E ⊆ D := Finset.filter_subset ..
  have closed (v) : IsSubuniverse (singleAlg (w v)) (domainFiber D E v) := by
    rw [show domainFiber D E v = (B v).elts from Set.ext (fun a => mem_boxDomains a)]
    exact (B v).closed
  let w' := inducedOp le closed
  let Y (v) : StrategyCarrier m := ⟨DomainAt E v,Fintype.ofFinite _,w' v,
    special_wnu_of_injective (domainIncl_hom le closed v) (domainIncl_injective le v) (hw v)⟩
  let g (v) (x : Y v) : (B v).alg := ⟨domainIncl le v x,
    (mem_boxDomains (C := fun k => (B k).elts) (domainIncl le v x)).mp x.property⟩
  let h (v) (x : (B v).alg) : Y v := ⟨x.val.val,(mem_boxDomains x.val).mpr x.property⟩
  have hg (v) : (Y v).Hom (B v).alg (g v) := fun _ _ => rfl
  have hh (v) : (B v).alg.Hom (Y v) (h v) := fun _ _ => rfl
  have sg (v) : Function.Surjective (g v) := fun x => ⟨h v x,rfl⟩
  have sh (v) : Function.Surjective (h v) := fun x => ⟨g v x,rfl⟩
  let U := domainIncl le u ⁻¹' C.elts
  obtain ⟨a,ha⟩ := C.live
  have ne : U.Nonempty := ⟨h u ⟨a,pin.choose_spec.1.subset ha⟩,ha⟩
  have typed : t.block (Y u) U := t.pull (hg u) (sg u) pin.choose_spec.2.2
  have inh (v) : ∃ a, (v,a) ∈ E := by
    obtain ⟨z,hz⟩ := (B v).live; exact ⟨z.val,(mem_boxDomains z).mpr hz⟩
  have cl' (r) := (net r).compatible_induced (cl r) le closed
  have red : ∃ F, StrategyReduction net E (fun v => t.block (Y v)) F ∧ domainFiber E F u ⊆ U := by
    rcases kind with rfl | rfl
    · exact binary_pin_extension one cl' inh ne typed
    · exact central_pin_extension one cl' (fun v => (Y v).special) inh ne typed
        (relative_central_loop hw cl cc B base one pin)
  obtain ⟨F,r,small⟩ := red
  refine ⟨F,r.subset,r.one,r.inhabited,fun v => t.pull (hh v) (sh v) (r.typed v),?_⟩
  intro z hz
  exact small (show (⟨z.val,r.subset hz⟩ : DomainAt E u) ∈ domainFiber E F u from hz)

end ZhukCSP.Simplified

