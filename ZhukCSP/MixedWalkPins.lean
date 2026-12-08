import ZhukCSP.MixedTreePins

namespace ZhukCSP

/-- A rooted tree that reads a particular walk from one distinguished
occurrence to its root. The implication holds over every restriction. -/
def Walk.ReadBy {net : J → Table V A} {u v} (p : Walk net u v) (t : SupportTree net v) :=
  ∃ start : t.At u, ∀ (D : Domains V A) (x : t.Pos → A), t.Realizes D x → p.Connects D (x start.val) (x t.root)

theorem Walk.readBy_step {net : J → Table V A} {u} (r : J) (i j : Fin (net r).arity)
    (p : Walk net u ((net r).scope i)) (kids : (k : Fin (net r).arity) → SupportTree net ((net r).scope k))
    (h : p.ReadBy (kids i)) : (p.step r i j).ReadBy (.row r j kids) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨⟨⟨i,s.val⟩,s.property⟩,fun D x hx => ⟨_,hx.1,hs D _ (hx.2 i),rfl⟩⟩

theorem Walk.exists_readBy {net : J → Table V A} {u v} (p : Walk net u v) :
    ∃ t, p.ReadBy t := by
  classical
  induction p with
  | nil => exact ⟨.leaf u,⟨(),rfl⟩,fun _ _ h => ⟨rfl,h⟩⟩
  | step r i j p ih =>
    obtain ⟨t,ht⟩ := ih
    let kids := Function.update (fun k : Fin (net r).arity => SupportTree.leaf (net := net) ((net r).scope k)) i t
    exact ⟨_,p.readBy_step r i j kids (by simpa [kids] using ht)⟩

/-- Closed-walk form of 8.26.1. Only the original instance is assumed
cycle-consistent. A later one-consistent stage can have different endpoints
in the target block. -/
theorem mixed_loops_meet [Fintype A] {net : J → Table V A} {S F : StrategyStage V A m}
    (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F) (cc : CycleConsistent net S.domains)
    {K : StrategyKind (m+2)} (nk : K ≠ .linear) {u} {B : Set (DomainAt F.domains u)}
    (block : K.Block (F.op u) B) (ne : B.Nonempty) : LoopsMeet net u B := by
  intro p
  obtain ⟨t,start,reads⟩ := p.exists_readBy
  obtain ⟨z,hs,he⟩ := t.mixed_pin_pair path cc nk block ne start ⟨t.root,t.label_root⟩
  exact ⟨_,hs,_,he,reads F.domains _ z.property⟩

/-- The two occurrences may belong to different variables of an expanded
cover. Only their images in the parent instance have to agree. -/
theorem expanded_tree_mixed_pins [Fintype A] {net : J → Table V A} {S F : StrategyStage V A m}
    (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F) (cc : CycleConsistent net S.domains)
    {child : K → Table W A} {D : Domains W A} (cover : ExpandedCover net F.domains child D)
    {v} (t : SupportTree child v) (i j : t.Pos) {u} (hi : cover.parent (t.label i) = u)
    (hj : cover.parent (t.label j) = u) {L : StrategyKind (m+2)} (nl : L ≠ .linear)
    {B : Set (DomainAt F.domains u)} (block : L.Block (F.op u) B) (ne : B.Nonempty) :
    ∃ z : t.relation D, (z.val i).val ∈ Subtype.val '' B ∧ (z.val j).val ∈ Subtype.val '' B := by
  obtain ⟨walk,lift⟩ := t.occurrence_pair_extension (cover.oneConsistent path.last.1) i j
  obtain ⟨parent,back⟩ := cover.parent_walk walk
  obtain ⟨a,ha,b,hb,hab⟩ := mixed_loops_meet path cc nl block ne (parent.reindex hi hj)
  obtain ⟨s,hs,ea,eb⟩ := lift _ _ (back _ _ ((parent.connects_reindex ..).mp hab))
  exact ⟨SupportTree.realization hs,⟨a,ha,ea.symm⟩,⟨b,hb,eb.symm⟩⟩

end ZhukCSP
