import ZhukCSP.RootPCIntersections
import ZhukCSP.AlgebraicTreeReductions
import ZhukCSP.MinimalStrategies

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (cl : ∀ r, (net r).CompatibleOn D w) {u : V} [Nonempty (DomainAt D u)]

include cl

/-- Every occurrence tree has a simultaneous PC pin at all occurrences
of u. Only the factor of u needs to be free. -/
theorem root_pc_tree_pins (one : OneConsistent net D) (inh : ∀ v, ∃ a, (v,a) ∈ D)
    (C : Subalg (domainAlg hw u)) (step : Step (.factor .pc) C (Subalg.full (domainAlg hw u)))
    (loops : LoopsMeet net u C.elts) {v} (t : SupportTree net v) : (t.pinned u C.elts).Nonempty := by
  classical
  obtain ⟨a,ha⟩ := inh v
  obtain ⟨s,hs,_⟩ := t.fill_root one ha
  let _ : Nonempty (t.relation D) := ⟨SupportTree.realization hs⟩
  let _ := Fintype.ofFinite (t.At u)
  exact root_pc_pairs (I := t.At u) (fun _ => C) (fun _ => step)
    (fun i => t.coord_hom cl i.val i.property) (fun i => t.coord_onto one i.val i.property)
    (fun i j => t.pinned_pair one loops i j)

variable [Fintype J] [DecidableEq V] [DecidableEq A]

/-- The existence part of 37 at a root PC pin. The resulting reduction
is closed, one-consistent, inhabited at every variable, and contained in
the pin. No freeness assumptions on the other domains are used. -/
theorem root_pc_feasible_reduction (cc : CycleConsistent net D) (inh : ∀ v, ∃ a, (v,a) ∈ D)
    (C : Subalg (domainAlg hw u)) (st : Step (.factor .pc) C (Subalg.full (domainAlg hw u))) :
    ∃ E, StrategyReduction net D (fun v B => IsSubuniverse (singleAlg (w v)) B) E ∧
      domainFiber D E u ⊆ C.elts := by
  classical
  let B : ∀ v, Set (DomainAt D v) := Function.update (fun _ => Set.univ) u C.elts
  have same : boxDomains D B = restrictDomains D (pinSet u C.elts) := by
    ext ⟨v,a⟩
    by_cases e : v = u
    · subst v; simp [boxDomains,restrictDomains,pinSet,B]
    · by_cases h : (v,a) ∈ D
      · simp [boxDomains,restrictDomains,pinSet,B,e,h]
      · simp [boxDomains,restrictDomains,h]
  have close (v) : IsSubuniverse (singleAlg (w v)) (B v) := by
    by_cases e : v = u
    · subst v; simpa [B] using C.closed
    · simp only [B,Function.update_of_ne e]; exact fun _ _ _ => trivial
  let E := enforce net (boxDomains D B)
  have specs := enforce_spec net (boxDomains D B)
  refine ⟨E,⟨specs.1.trans (Finset.filter_subset ..),specs.2.1,fun v => ?_,enforce_closed_box cl B close⟩,?_⟩
  · obtain ⟨t,h⟩ := enforce_tree_domains net (boxDomains D B) v
    obtain ⟨s,hs⟩ := root_pc_tree_pins hw cl cc.1 inh C st (cycle_loops_meet cc C.live) t
    refine ⟨(s.val t.root).val,(h _).mpr ?_⟩; rw [same]
    exact (t.holds_pin_iff C.elts _).mpr ⟨s,hs,rfl⟩
  · intro a ha
    have h := (mem_boxDomains a).mp (specs.1 ha)
    simpa [B] using h

/-- On BA- and center-free root domains, the reduction in 37 can be
chosen with PC subuniverses at every variable in the clone presentation. -/
theorem root_pc_strategy (cc : CycleConsistent net D) (inh : ∀ v, ∃ a, (v,a) ∈ D)
    (free : ∀ v, BACFree (domainAlg hw v)) (C : Subalg (domainAlg hw u))
    (st : Step (.factor .pc) C (Subalg.full (domainAlg hw u))) :
    ∃ E ⊆ D, StrategyReduction net D (fun v => PCSubuniverse (w v)) E ∧ domainFiber D E u ⊆ C.elts :=
  extend_pc_block cc cl hw (fun v => (free v).relational) (fun v => (free v).1)
    inh C.live (root_pc_subuniverse st)

end ZhukCSP.Simplified
