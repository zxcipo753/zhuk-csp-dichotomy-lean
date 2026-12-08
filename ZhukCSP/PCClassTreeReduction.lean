import ZhukCSP.CoveredPCClassBoxes
import ZhukCSP.StrongTreeClosure

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] [Fintype J] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- Actual tree reduction on a covering in Theorem 42. Nonemptiness
comes from transporting the pruned original PC box to the covering.
Pruning on the covering itself can produce a larger set. -/
theorem pc_class_tree_reduction (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) (L : CompatibleCover net S)
    [∀ v, Nonempty (DomainAt L.map.stage.domains v)] (u : V) {C : Subalg (domainAlg S.special u)}
    (step : Step (.factor .pc) C (Subalg.full (domainAlg S.special u)))
    (key : A → Q) (d : Q) (pin : ∀ a : DomainAt S.domains u, a ∈ C.elts ↔ key a.val = d) :
    ∃ (D : Domains L.Vars A) (tree : ∀ v, SupportTree L.child v)
      (U : ∀ v, Subalg (domainAlg L.map.stage.special v)),
      (∀ v a, (v,a) ∈ D ↔ (v,a) ∈ L.domains ∧ (L.map.parent v = u → key a = d)) ∧
      (∀ v a, (tree v).Holds D a.val ↔ a ∈ (U v).elts) ∧
      (∀ v, Strong (U v) (Subalg.full (domainAlg L.map.stage.special v))) ∧
      OneConsistent L.child (boxDomains L.domains (fun v => (U v).elts)) := by
  classical
  let _ := L.finiteRows; let _ := Fintype.ofFinite L.Rows
  let B v := Subalg.full (domainAlg S.special v)
  let G := Function.update B u C
  let T := boxDomains S.domains (fun v => (G v).elts)
  let E := enforce net T
  have es := enforce_spec net T
  have under : E ⊆ S.domains := es.1.trans (Finset.filter_subset ..)
  have inhabited (v : V) : ∃ a, (v,a) ∈ E := by
    obtain ⟨t,law⟩ := enforce_tree_domains net T v
    obtain ⟨x,inside⟩ := relative_pc_tree_pins S.special cl cc B (fun _ => .refl _)
      ((full_box_domains S).symm ▸ cc.1) step t
    let a := SupportTree.coord t.root t.label_root x
    exact ⟨a.val,(law a.val).mpr ((Set.ext_iff.mp (t.box_root_image (fun j => (G j).elts)) a).mpr ⟨x,inside,rfl⟩)⟩
  have top (v a) (h : (v,a) ∈ T) : v=u → key a=d := by
    rintro rfl
    let b : DomainAt S.domains v := ⟨a,(Finset.mem_filter.mp h).1⟩
    exact (pin b).mp (by simpa only [G,Function.update_self] using (mem_boxDomains b).mp h)
  obtain ⟨P,typed,how⟩ := cover_pc_class_box L u step key d pin
  let D := boxDomains L.domains (fun v => (P v).elts)
  have mem (v a) : (v,a) ∈ D ↔ (v,a) ∈ L.domains ∧ (L.map.parent v=u → key a=d) := by
    constructor
    · intro h; have hd := (Finset.mem_filter.mp h).1
      exact ⟨hd,(how v _).mp ((mem_boxDomains ⟨a,hd⟩).mp h)⟩
    · rintro ⟨hd,h⟩; exact (mem_boxDomains ⟨a,hd⟩).mpr ((how v _).mpr h)
  let lifted := L.map.restrictedDomains E
  have sub : lifted ⊆ D := by
    rintro ⟨v,a⟩ h
    have e := (L.map.mem_restrictedDomains under v a).mp h
    exact (mem v a).mpr ⟨(L.map.domain _ _).mpr (under e),top _ _ (es.1 e)⟩
  let K := enforce L.child D
  have ks := enforce_spec L.child D
  have keep := ks.2.2 lifted sub ((L.map.onRestriction under).oneConsistent es.2.1)
  have kin (v) : ∃ a, (v,a) ∈ K := by
    obtain ⟨a,h⟩ := inhabited (L.map.parent v)
    exact ⟨a,keep ((L.map.mem_restrictedDomains under _ _).mpr h)⟩
  have base (v) : Strong (P v) (Subalg.full (domainAlg L.map.stage.special v)) :=
    (typed v).elim (fun eqn => eqn ▸ .refl _) (fun edge => .cons edge (.refl _))
  choose U sets roots using fun v => enforce_strong_fibre L.map.stage.special L.closed (L.map.oneConsistent cc.1) P base v (kin v)
  choose tree tests using enforce_tree_domains L.child D
  have eqn : boxDomains L.domains (fun v => (U v).elts) = K := by
    ext ⟨v,a⟩
    exact ⟨fun h => (Set.ext_iff.mp (sets v) _).mp ((mem_boxDomains ⟨a,(Finset.mem_filter.mp h).1⟩).mp h),
      fun h => (mem_boxDomains ⟨a,(mem _ _).mp (ks.1 h) |>.1⟩).mpr ((Set.ext_iff.mp (sets v) _).mpr h)⟩
  exact ⟨D,tree,U,mem,fun v a => (tests v a.val).symm.trans (Set.ext_iff.mp (sets v) a).symm,
    fun v => (roots v).trans (base v),eqn.symm ▸ ks.2.1⟩

end ZhukCSP.Simplified
