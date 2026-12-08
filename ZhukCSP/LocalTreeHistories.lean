import ZhukCSP.LocalStrongBoxes

namespace ZhukCSP.Simplified

theorem AbsorptionChain.clip {X : StrategyCarrier m} {C P B : Subalg X} (chain : AbsorptionChain C B)
    (lower : C.elts ⊆ P.elts) (upper : P.elts ⊆ B.elts) : AbsorptionChain C P := by
  have hid : X.Hom X id := fun _ _ => rfl
  have live : ∃ a ∈ P.elts, id a ∈ C.elts := by obtain ⟨a,ha⟩ := C.live; exact ⟨a,lower ha,ha⟩
  obtain ⟨old,step⟩ := absorption_trace P hid chain live
  have l : P.trace C hid live = C := Subalg.ext (Set.ext fun _ => ⟨And.right,fun h => ⟨lower h,h⟩⟩)
  have r : P.trace B hid old = P := Subalg.ext (Set.ext fun _ => ⟨And.left,fun h => ⟨h,upper h⟩⟩)
  rwa [l,r] at step

noncomputable abbrev domainAlg [Fintype A] {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (v : V) : StrategyCarrier m :=
  ⟨DomainAt D v,Fintype.ofFinite _,w v,hw v⟩

/-- Corollary 36 for reductions obtained by arbitrary BA/central histories
at each variable. The output chain is relative to the input pin in the
original domain. Different vertices may have unrelated terms and histories. -/
theorem tree_closure_local_history {J : Type} [Fintype A] [DecidableEq A] [DecidableEq V] [Fintype J]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (one : OneConsistent net D) [∀ v, Nonempty (DomainAt D v)]
    (B : ∀ v, Subalg (domainAlg hw v))
    (hist : ∀ v, AbsorptionChain (B v) (Subalg.full (domainAlg hw v)))
    (E : Domains V A) (maximal : Maximal (fun F => F ⊆ boxDomains D (fun v => (B v).elts) ∧ OneConsistent net F) E)
    (inh : ∀ v, ∃ a, (v,a) ∈ E) (v : V) :
    ∃ C : Subalg (domainAlg hw v), C.elts = domainFiber D E v ∧ AbsorptionChain C (B v) := by
  classical
  let sets := fun v => (B v).elts
  have le : E ⊆ boxDomains D sets := maximal.1.1
  obtain ⟨t,eval⟩ := enforce_tree_domains net (boxDomains D sets) v
  have eqE := (maximal_tree_reduction maximal).1
  have fibres : domainFiber D E v = SupportTree.coord t.root t.label_root '' t.box sets :=
    (Set.ext (fun a => eqE ▸ eval a.val)).trans (t.box_root_image sets)
  obtain ⟨a,ha⟩ := inh v
  have base : (v,a) ∈ D := (Finset.filter_subset ..) (le ha)
  obtain ⟨z,hz,_⟩ := (Set.ext_iff.mp fibres (⟨a,base⟩ : DomainAt D v)).mp ha
  let _ := Fintype.ofFinite t.Pos
  let X : StrategyCarrier m :=
    ⟨t.relation D,Fintype.ofFinite _,subOp (t.relation_closed cl),t.realization_special cl hw⟩
  let _ : Nonempty X := ⟨z⟩
  let P := Subalg.full X
  let g (i : t.Pos) := SupportTree.coord (D := D) (t := t) i rfl
  have hom (i : t.Pos) : X.Hom (domainAlg hw (t.label i)) (g i) := t.coord_hom cl i rfl
  have out : X.Hom (domainAlg hw v) (SupportTree.coord (t := t) t.root t.label_root) :=
    t.coord_hom cl t.root t.label_root
  obtain ⟨old,chain⟩ := local_box_image P hom (fun i => hist (t.label i)) ⟨z,trivial,hz⟩ out
  let C := (P.box (fun i => B (t.label i)) hom ⟨z,trivial,hz⟩).image out
  have ec : C.elts = domainFiber D E v := by
    rw [fibres]; ext a
    exact ⟨fun ⟨x,h,e⟩ => ⟨x,h.2,e⟩,fun ⟨x,h,e⟩ => ⟨x,⟨trivial,h⟩,e⟩⟩
  refine ⟨C,ec,chain.clip (fun a h => (mem_boxDomains a).mp (le ((Set.ext_iff.mp ec a).mp h))) ?_⟩
  intro a _
  obtain ⟨x,eqn⟩ := t.coord_onto one t.root t.label_root a
  exact ⟨x,⟨trivial,fun _ => trivial⟩,eqn⟩

end ZhukCSP.Simplified
