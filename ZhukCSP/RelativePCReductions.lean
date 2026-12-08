import ZhukCSP.RelativePCTreePins
import ZhukCSP.DividingTableConsistency

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- Both PC assertions of Lemma 37. The same maximal feasible reduction
is strong at every variable, and MPC at each individual S-free parent.
The ambient network supplies cycle consistency. -/
theorem relative_pc_pin_extension (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (one : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    {u} {C : Subalg (domainAlg hw u)} (pin : Step (.factor .pc) C (B u)) :
    ∃ E, OneConsistent net E ∧ (∀ v, ∃ a, (v,a) ∈ E) ∧ domainFiber D E u ⊆ C.elts ∧
      ∀ v, ∃ U : Subalg (domainAlg hw v), U.elts = domainFiber D E v ∧ Strong U (B v) ∧
        (SFree (B v).alg → MultiStep .pc U (B v)) := by
  classical
  let U := Function.update B u C
  let E := enforce net (boxDomains D (fun v => (U v).elts))
  have spec := enforce_spec net (boxDomains D (fun v => (U v).elts))
  have steps (v) : MultiStep .pc (U v) (B v) := by
    by_cases e : v=u
    · subst v; rw [show U u = C from Function.update_self ..]
      apply multi_of_weak_family (fun _ : Unit => C) (fun _ => Or.inr pin)
      exact fun x => ⟨fun hx => ⟨pin.choose_spec.1.subset hx,fun _ => hx⟩,fun h => h.2 ()⟩
    · rw [show U v = B v from Function.update_of_ne e ..]; exact MultiStep.refl _ _
  have fibers (v) : ∃ t : SupportTree net v, domainFiber D E v =
      SupportTree.coord t.root t.label_root '' t.box (fun k => (U k).elts) := by
    obtain ⟨t,h⟩ := enforce_tree_domains net (boxDomains D (fun k => (U k).elts)) v
    exact ⟨t,(Set.ext (fun (a : DomainAt D v) => h a.val)).trans (t.box_root_image _)⟩
  have every (v) (t : SupportTree net v) := relative_pc_tree_pins hw cl cc B base one pin t
  have inh (v) : ∃ a, (v,a) ∈ E := by
    obtain ⟨t,read⟩ := fibers v; obtain ⟨x,hx⟩ := every v t
    exact ⟨_,(Set.ext_iff.mp read _).mpr ⟨x,hx,rfl⟩⟩
  refine ⟨E,spec.2.1,inh,fun a ha => ?_,fun v => ?_⟩
  · simpa only [U,Function.update_self] using (mem_boxDomains a).mp (spec.1 ha)
  · obtain ⟨t,read⟩ := fibers v; obtain ⟨x,hx⟩ := every v t
    let _ := Fintype.ofFinite t.Pos
    let W : StrategyCarrier m := ⟨t.relation D,Fintype.ofFinite _,subOp (t.relation_closed cl),t.realization_special cl hw⟩
    let _ : Nonempty W := ⟨x⟩
    let ev (k : t.Pos) : W → domainAlg hw (t.label k) := SupportTree.coord k rfl
    have h (k : t.Pos) : W.Hom _ (ev k) := t.coord_hom cl k rfl
    have sur (k : t.Pos) : Function.Surjective (ev k) := t.coord_onto cc.1 k rfl
    let out : W → domainAlg hw v := SupportTree.coord t.root t.label_root
    have hh : W.Hom _ out := t.coord_hom cl t.root t.label_root
    have sh : Function.Surjective out := t.coord_onto cc.1 t.root t.label_root
    obtain ⟨old,root,st⟩ := subdirect_multi_box h sur (fun i => base (t.label i)) (fun i => steps (t.label i)) ⟨x,hx⟩
    let P := subdirectBox (fun i => B (t.label i)) h sur old
    let H := subdirectBox (fun i => U (t.label i)) h sur ⟨x,hx⟩
    have eqn : P.image hh = B v := by
      apply Subalg.ext; ext a
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact (mem_boxDomains (out s)).mp ((congrArg (fun l => (l,(s.val t.root).val) ∈
          boxDomains D (fun i => (B i).elts)) t.label_root).mp ((mem_boxDomains (s.val t.root)).mpr (hs t.root)))
      · intro ha
        have q : (v,a.val) ∈ boxDomains D (fun i => (B i).elts) := (mem_boxDomains a).mpr ha
        obtain ⟨s,inside,e⟩ := t.extend_inside (Finset.filter_subset ..) one t.root
          ((congrArg (fun l => (l,a.val) ∈ boxDomains D (fun i => (B i).elts)) t.label_root).mpr q)
        exact ⟨s,fun k => (mem_boxDomains (C := fun i => (B i).elts) (s.val k)).mp (inside k),Subtype.ext e⟩
    refine ⟨H.image hh,read.symm,?_,fun free => eqn ▸ typed_multi_image hh sh root (eqn.symm ▸ free) st⟩
    have hroot := st.strong_root root
    obtain ⟨_,_,_,membership⟩ := st
    exact eqn ▸ forward_strong_segment hh sh root (strong_of_included
      hroot root (fun x hx => ((membership x).mp hx).1))

end ZhukCSP.Simplified

