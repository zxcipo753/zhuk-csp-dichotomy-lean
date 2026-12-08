import ZhukCSP.FiniteStrongBoxes
import ZhukCSP.AlgebraicTreeReductions

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- For each inhabited output fibre of pruning, its occurrence tree is a
subdirect witness algebra on the original domains. The projection of its mixed
strong box is a strong descendant of the input pin on that variable. -/
theorem enforce_strong_fibre (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (one : OneConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (hist : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) (v : V)
    (inh : ∃ a, (v,a) ∈ enforce net (boxDomains D (fun i => (B i).elts))) :
    ∃ C : Subalg (domainAlg hw v), C.elts = domainFiber D (enforce net (boxDomains D (fun i => (B i).elts))) v ∧
      Strong C (B v) := by
  classical
  let sets := fun i => (B i).elts
  let E := enforce net (boxDomains D sets)
  have le : E ⊆ boxDomains D sets := (enforce_spec net _).1
  obtain ⟨t,ev⟩ := enforce_tree_domains net (boxDomains D sets) v
  have fibres : domainFiber D E v = SupportTree.coord t.root t.label_root '' t.box sets :=
    (Set.ext (fun (a : DomainAt D v) => ev a.val)).trans (t.box_root_image sets)
  obtain ⟨a,ha⟩ := inh
  have da : (v,a) ∈ D := (Finset.filter_subset ..) (le ha)
  obtain ⟨z,hz,_⟩ := (Set.ext_iff.mp fibres (⟨a,da⟩ : DomainAt D v)).mp ha
  let _ := Fintype.ofFinite t.Pos
  let X : StrategyCarrier m :=
    ⟨t.relation D,Fintype.ofFinite _,subOp (t.relation_closed cl),t.realization_special cl hw⟩
  let _ : Nonempty X := ⟨z⟩
  let Y (i : t.Pos) := domainAlg hw (t.label i)
  let g (i : t.Pos) := SupportTree.coord (D := D) (t := t) i rfl
  have hom (i : t.Pos) : X.Hom (Y i) (g i) := t.coord_hom cl i rfl
  have sur (i : t.Pos) : Function.Surjective (g i) := t.coord_onto one i rfl
  have out : X.Hom (domainAlg hw v) (SupportTree.coord (t := t) t.root t.label_root) :=
    t.coord_hom cl t.root t.label_root
  let P := subdirectBox (fun i => B (t.label i)) hom sur ⟨z,hz⟩
  have root : Strong P (Subalg.full X) :=
    strong_family_meet _ (fun i => strong_pull (hom i) (sur i) (hist (t.label i))) ⟨z,hz⟩
  let C := P.image out
  have eqn : C.elts = domainFiber D E v := fibres.symm
  have strongC := forward_strong_root out (t.coord_onto one t.root t.label_root) root
  exact ⟨C,eqn,strong_of_included strongC (hist v) (fun x hx =>
    (mem_boxDomains x).mp (le ((Set.ext_iff.mp eqn x).mp hx)))⟩

/-- Corollary 36 with maximality among algebraic one-consistent reductions. -/
theorem maximal_strong_tree_reduction (hw : ∀ v, SpecialWNU (w v)) (cl : ∀ r, (net r).CompatibleOn D w)
    (one : OneConsistent net D) [∀ v, Nonempty (DomainAt D v)] (B : ∀ v, Subalg (domainAlg hw v))
    (hist : ∀ v, Strong (B v) (Subalg.full (domainAlg hw v))) {E : Domains V A}
    (maximal : Maximal (fun F => F ⊆ boxDomains D (fun i => (B i).elts) ∧ OneConsistent net F ∧
      ∀ i, IsSubuniverse (singleAlg (w i)) (domainFiber D F i)) E)
    (inh : ∀ v, ∃ a, (v,a) ∈ E) (v : V) :
    ∃ C : Subalg (domainAlg hw v), C.elts = domainFiber D E v ∧ Strong C (B v) := by
  obtain ⟨eqn,_⟩ := maximal_algebraic_tree_reduction cl (fun i => (B i).elts) (fun i => (B i).closed) maximal
  subst E
  exact enforce_strong_fibre hw cl one B hist v (inh v)

end ZhukCSP.Simplified

