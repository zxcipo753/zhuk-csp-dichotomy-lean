import ZhukCSP.RelativePCPinFamilies
import ZhukCSP.RelativeCentralTreePins

namespace ZhukCSP.Simplified

variable [Fintype A] [DecidableEq V] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- A tree has a realization in the mixed parent with every occurrence of
one variable in its specified PC pin. Cycle consistency supplies the pairs
on the original domains; one-consistency supplies the individual lifts. -/
theorem relative_pc_tree_pins (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (one : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    {u} {C : Subalg (domainAlg hw u)} (pin : Step (.factor .pc) C (B u)) {v} (t : SupportTree net v) :
    (t.box (D := D) (fun k => ((Function.update B u C) k).elts)).Nonempty := by
  classical
  let E := boxDomains D (fun k => (B k).elts)
  have le : E ⊆ D := Finset.filter_subset ..
  let _ := Fintype.ofFinite t.Pos
  let W : StrategyCarrier m := ⟨t.relation D,Fintype.ofFinite _,subOp (t.relation_closed cl),t.realization_special cl hw⟩
  let maps (k : t.Pos) : W → domainAlg hw (t.label k) := SupportTree.coord k rfl
  have hm (k : t.Pos) : W.Hom _ (maps k) := t.coord_hom cl k rfl
  have sm (k : t.Pos) : Function.Surjective (maps k) := t.coord_onto cc.1 k rfl
  let ev (k : t.At u) : W → domainAlg hw u := SupportTree.coord k.val k.property
  have h (k : t.At u) : W.Hom _ (ev k) := t.coord_hom cl k.val k.property
  have sur (k : t.At u) : Function.Surjective (ev k) := t.coord_onto cc.1 k.val k.property
  obtain ⟨c,hc⟩ := C.live; obtain ⟨σ,st⟩ := pin
  have pc : (u,c.val) ∈ E := (mem_boxDomains c).mpr (st.1.subset hc)
  have witness (k : t.Pos) (z : domainAlg hw (t.label k)) (bz : z ∈ (B _).elts) :
      ∃ x : W, x ∈ t.box (fun i => (B i).elts) ∧ (x.val k).val = z.val := by
    obtain ⟨x,inside,e⟩ := t.extend_inside le one k ((mem_boxDomains z).mpr bz)
    exact ⟨x,fun j => (mem_boxDomains (x.val j)).mp (inside j),e⟩
  obtain ⟨z,bz⟩ := (B (t.label t.root)).live
  obtain ⟨a,pa,_⟩ := witness t.root z bz
  let _ : Nonempty W := ⟨a⟩
  let P := subdirectBox (fun k => B (t.label k)) hm sm ⟨a,pa⟩
  have root : Strong P (Subalg.full W) := strong_family_meet _ (fun k => strong_pull (hm k) (sm k) (base _)) _
  have sub (k : t.At u) : P.elts ⊆ ((B u).preimage (h k) (sur k)).elts := by
    rintro x px; obtain ⟨k,e⟩ := k; subst u; exact px k
  have live (k : t.At u) : (P.elts ∩ (C.preimage (h k) (sur k)).elts).Nonempty := by
    have atK : (t.label k.val,c.val) ∈ E := by rw [k.property]; exact pc
    obtain ⟨x,inside,eqn⟩ := t.extend_inside le one k.val atK
    have e : ev k x = c := Subtype.ext eqn
    exact ⟨x,fun j => (mem_boxDomains (x.val j)).mp (inside j),(congrArg (· ∈ C.elts) e).mpr hc⟩
  have pair (i j : t.At u) : ((C.preimage (h i) (sur i)).elts ∩ (C.preimage (h j) (sur j)).elts).Nonempty := by
    obtain ⟨s,rs,si,sj⟩ := t.equal_parent_pair cc i.val j.val i.property j.property c.property
    let z : W := SupportTree.realization rs
    have ei : ev i z = c := Subtype.ext si
    have ej : ev j z = c := Subtype.ext sj
    exact ⟨z,(congrArg (· ∈ C.elts) ei).mpr hc,(congrArg (· ∈ C.elts) ej).mpr hc⟩
  obtain ⟨x,px,pinned⟩ := pc_family_inside_parent (fun i => strong_pull (h i) (sur i) (base u))
    (fun i => stepAt_pull (h i) (sur i) st) root sub live pair
  refine ⟨x,fun k => ?_⟩
  by_cases eqn : t.label k = u
  · subst u; simpa only [Function.update_self] using (show x.val k ∈ C.elts from pinned ⟨k,rfl⟩)
  · simpa only [Function.update_of_ne eqn] using (show x.val k ∈ (B (t.label k)).elts from px k)

end ZhukCSP.Simplified

