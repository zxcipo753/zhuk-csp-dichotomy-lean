import ZhukCSP.MixedWalkPins

namespace ZhukCSP

namespace ExpandedCover
variable {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (cover : ExpandedCover net D child E)

noncomputable def restrictedDomains (F : Domains V A) : Domains W A := by
  classical exact E.filter (fun z => (cover.parent z.1,z.2) ∈ F)

theorem mem_restrictedDomains {F : Domains V A} (le : F ⊆ D) (v a) :
    (v,a) ∈ cover.restrictedDomains F ↔ (cover.parent v,a) ∈ F := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(cover.domain v a).mpr (le h),h⟩⟩

/-- Both kinds of expanded-cover row survive a restriction pulled back
along the original parent map, including equalities of repeated occurrences. -/
def onRestriction {F : Domains V A} (le : F ⊆ D) :
    ExpandedCover net F child (cover.restrictedDomains F) where
  parent := cover.parent
  domain := cover.mem_restrictedDomains le
  row k := by
    cases cover.row k with
    | weak r cols sc inj lift =>
      refine .weak r cols sc inj (fun t ht => ?_)
      have old := lift t ⟨ht.1,fun i => le (ht.2.1 i),ht.2.2⟩
      exact ⟨old.1,fun j => (cover.mem_restrictedDomains le _ _).mpr
        ((congrArg (fun v => (v,t (cols j)) ∈ F) (sc j)).mpr (ht.2.1 _)),old.2.2⟩
    | diagonal v sc lift =>
      refine .diagonal v sc (fun a ha => ?_)
      have old := lift a (le ha)
      exact ⟨old.1,fun j => (cover.mem_restrictedDomains le _ _).mpr ((congrArg (fun u => (u,a) ∈ F) (sc j)).mpr ha),old.2.2⟩

end ExpandedCover

/-- Corollary 8.26.1 starting with the covering on the initial domains.
The final child domains are constructed by pulling back the strategy. -/
theorem zhuk_8_26_1 [Fintype A] {net : J → Table V A} {S F : StrategyStage V A m}
    (p : StrategyStage.Prefix (StrategyStage.OneOn net) S F) (cc : CycleConsistent net S.domains)
    {child : K → Table W A} {D : Domains W A} (cover : ExpandedCover net S.domains child D)
    {v} (t : SupportTree child v) (i j : t.Pos) {u} (hi : cover.parent (t.label i) = u)
    (hj : cover.parent (t.label j) = u) {L : StrategyKind (m+2)} (nl : L ≠ .linear)
    {B : Set (DomainAt F.domains u)} (block : L.Block (F.op u) B) (ne : B.Nonempty) :
    ∃ z : t.relation (cover.restrictedDomains F.domains),
      (z.val i).val ∈ Subtype.val '' B ∧ (z.val j).val ∈ Subtype.val '' B :=
  expanded_tree_mixed_pins p cc (cover.onRestriction p.inside.subset) t i j hi hj nl block ne

end ZhukCSP
