import ZhukCSP.CentralPairDescent
import ZhukCSP.StrongTreeClosure
import ZhukCSP.MixedWalkPins

namespace ZhukCSP.Simplified

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- The two selected occurrences can satisfy the same central pin with
every occurrence inside its prescribed mixed strong parent. -/
theorem relative_central_tree_pair (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (one : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    {u} {C : Subalg (domainAlg hw u)} (pin : Step (.localStep .central) C (B u))
    {v} (t : SupportTree net v) (i j : t.At u) :
    ∃ z ∈ t.box (fun k => (B k).elts), SupportTree.coord i.val i.property z ∈ C.elts ∧
      SupportTree.coord j.val j.property z ∈ C.elts := by
  classical
  let E := boxDomains D (fun k => (B k).elts)
  have le : E ⊆ D := Finset.filter_subset ..
  let _ := Fintype.ofFinite t.Pos
  let W : StrategyCarrier m := ⟨t.relation D,Fintype.ofFinite _,subOp (t.relation_closed cl),t.realization_special cl hw⟩
  obtain ⟨c,hc⟩ := C.live
  obtain ⟨σ,st⟩ := pin
  have parentc : (u,c.val) ∈ E := (mem_boxDomains c).mpr (st.1.subset hc)
  let ev (k : t.At u) : W → domainAlg hw u := SupportTree.coord k.val k.property
  have h (k : t.At u) : W.Hom (domainAlg hw u) (ev k) := t.coord_hom cl k.val k.property
  have sur (k : t.At u) : Function.Surjective (ev k) := t.coord_onto cc.1 k.val k.property
  obtain ⟨z,rz,zi,zj⟩ := t.equal_parent_pair cc i.val j.val i.property j.property c.property
  let z₀ : W := SupportTree.realization rz
  let _ : Nonempty W := ⟨z₀⟩
  let maps (k : t.Pos) : W → domainAlg hw (t.label k) := SupportTree.coord k rfl
  have hm (k : t.Pos) : W.Hom _ (maps k) := t.coord_hom cl k rfl
  have sm (k : t.Pos) : Function.Surjective (maps k) := t.coord_onto cc.1 k rfl
  have witness (k : t.At u) : ∃ x : W, x ∈ t.box (fun v => (B v).elts) ∧ ev k x = c := by
    have atK : (t.label k.val,c.val) ∈ E := by rw [k.property]; exact parentc
    obtain ⟨x,inside,eqn⟩ := t.extend_inside le one k.val atK
    exact ⟨x,fun l => (mem_boxDomains (x.val l)).mp (inside l),Subtype.ext eqn⟩
  obtain ⟨a,pa,ea⟩ := witness i; obtain ⟨d,pd,ed⟩ := witness j
  let P := subdirectBox (fun k => B (t.label k)) hm sm ⟨a,pa⟩
  have root : Strong P (Subalg.full W) := strong_family_meet _
    (fun k => strong_pull (hm k) (sm k) (base (t.label k))) ⟨a,pa⟩
  have fits (k : t.At u) (x : W) (px : x ∈ P.elts) : ev k x ∈ (B u).elts := by
    obtain ⟨k,e⟩ := k; subst u; exact px k
  have zi' : ev i z₀ = c := Subtype.ext zi
  have zj' : ev j z₀ = c := Subtype.ext zj
  have inPin (k : t.At u) (y : W) (eqn : ev k y = c) : y ∈ (C.preimage (h k) (sur k)).elts :=
    (congrArg (· ∈ C.elts) eqn).mpr hc
  obtain ⟨x,px,ix,jx⟩ := central_pair_in_strong_parent
    (strong_pull (h i) (sur i) (base u)) (strong_pull (h j) (sur j) (base u))
    (stepAt_pull (h i) (sur i) st) (stepAt_pull (h j) (sur j) st) root
    ⟨z₀,inPin i z₀ zi',inPin j z₀ zj'⟩ ⟨a,fits j a pa,inPin i a ea,pa⟩ ⟨d,fits i d pd,inPin j d ed,pd⟩
  exact ⟨x,px,ix,jx⟩

/-- The corresponding closed-walk test holds on the one-consistent parent,
including walks which cease to return each individual parent value to itself. -/
theorem relative_central_loop (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (one : OneConsistent net (boxDomains D (fun v => (B v).elts)))
    {u} {C : Subalg (domainAlg hw u)} (pin : Step (.localStep .central) C (B u)) :
    let E := boxDomains D (fun v => (B v).elts)
    LoopsMeet (D := E) net u (domainIncl (show E ⊆ D by classical exact Finset.filter_subset ..) u ⁻¹' C.elts) := by
  intro E p
  obtain ⟨t,start,read⟩ := p.exists_readBy
  obtain ⟨x,bx,hs,hr⟩ := relative_central_tree_pair hw cl cc B base one pin t start ⟨t.root,t.label_root⟩
  have real : t.Realizes E (fun k => (x.val k).val) :=
    (t.realizes_restrict _ _).mpr ⟨x.property,fun k => ⟨_,bx k,rfl⟩⟩
  have atU (k : t.At u) : (u,(x.val k.val).val) ∈ E :=
    (congrArg (fun l => (l,(x.val k.val).val) ∈ E) k.property).mp (SupportTree.mem_of_realizes real k.val)
  exact ⟨⟨_,atU start⟩,hs,⟨_,atU ⟨t.root,t.label_root⟩⟩,hr,read E _ real⟩

end ZhukCSP.Simplified

