import ZhukCSP.TreeGluing

namespace ZhukCSP.SupportTree

variable {net : J → Table V A} {D : Domains V A}

theorem meet_pair_cross {v} {l r : SupportTree net v} {i : l.Pos} {j : r.Pos}
    (hl : l.PairExtension D i l.root) (hr : r.PairExtension D r.root j) :
    (l.meet r).PairExtension D (.inl i) (.inr j) := by
  obtain ⟨p,hp⟩ := path_to_root hl
  obtain ⟨q,hq⟩ := path_from_root hr
  refine ⟨p.append q,fun a b h => ?_⟩
  obtain ⟨c,h1,h2⟩ := (Walk.connects_append ..).mp h
  obtain ⟨s,hs,ei,es⟩ := hp _ _ h1
  obtain ⟨u,hu,eu,ej⟩ := hq _ _ h2
  exact ⟨Sum.elim s u,⟨hs,hu,es.trans eu.symm⟩,ei,ej⟩

theorem row_pair_cross (one : OneConsistent net D) (r : J) (i k l : Fin (net r).arity)
    (kids : (j : Fin (net r).arity) → SupportTree net ((net r).scope j))
    (ne : k ≠ l) {x : (kids k).Pos} {y : (kids l).Pos}
    (hk : (kids k).PairExtension D x (kids k).root)
    (hl : (kids l).PairExtension D (kids l).root y) :
    (row r i kids).PairExtension D ⟨k,x⟩ ⟨l,y⟩ := by
  obtain ⟨p,hp⟩ := path_to_root hk
  obtain ⟨q,hq⟩ := path_from_root hl
  refine ⟨(p.step r k l).append q,fun a b h => ?_⟩
  obtain ⟨c,⟨z,hz,h1,ez⟩,h2⟩ := (Walk.connects_append ..).mp h
  obtain ⟨s,hs,ex,es⟩ := hp _ _ h1
  obtain ⟨u,hu,eu,ey⟩ := hq _ _ h2
  obtain ⟨t,ht,ek,el⟩ := glue_row_two one r i k l kids ne hz hs hu es (eu.trans ez.symm)
  exact ⟨t,ht,(ek x).trans ex,(el y).trans ey⟩

/-- Every assignment of endpoint values along the selected path extends to
the whole tree. Branches off the path are filled by one-consistency. -/
theorem occurrence_pair_extension (one : OneConsistent net D) {v} (t : SupportTree net v)
    (i j : t.Pos) : t.PairExtension D i j := by
  induction t with
  | leaf v =>
    exact ⟨.nil v,fun a b h => ⟨fun _ => a,h.2,rfl,h.1⟩⟩
  | meet l r hl hr =>
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        obtain ⟨p,hp⟩ := hl i j
        refine ⟨p,fun a b h => ?_⟩
        obtain ⟨s,hs,ei,ej⟩ := hp _ _ h
        obtain ⟨u,hu,e⟩ := r.fill_root one (root_mem_realization hs)
        exact ⟨Sum.elim s u,⟨hs,hu,e.symm⟩,ei,ej⟩
      | inr j => exact meet_pair_cross (hl i l.root) (hr r.root j)
    | inr i =>
      cases j with
      | inl j =>
        obtain ⟨p,hp⟩ := meet_pair_cross (hr i r.root) (hl l.root j)
        refine ⟨p,fun a b h => ?_⟩
        obtain ⟨s,hs,ei,ej⟩ := hp _ _ h
        exact ⟨Sum.elim (s ∘ Sum.inr) (s ∘ Sum.inl),⟨hs.2.1,hs.1,hs.2.2.symm⟩,ei,ej⟩
      | inr j =>
        obtain ⟨p,hp⟩ := hr i j
        refine ⟨p,fun a b h => ?_⟩
        obtain ⟨s,hs,ei,ej⟩ := hp _ _ h
        obtain ⟨u,hu,e⟩ := l.fill_root one (root_mem_realization hs)
        exact ⟨Sum.elim u s,⟨hu,hs,e⟩,ei,ej⟩
  | row r n kids ih =>
    obtain ⟨k,x⟩ := i
    obtain ⟨l,y⟩ := j
    by_cases h : k = l
    · subst l
      obtain ⟨p,hp⟩ := ih k x y
      refine ⟨p,fun a b h => ?_⟩
      obtain ⟨s,hs,ex,ey⟩ := hp _ _ h
      obtain ⟨u,hu,e⟩ := glue_row_one one r n k kids hs
      exact ⟨u,hu,(e x).trans ex,(e y).trans ey⟩
    · exact row_pair_cross one r n k l kids h (ih k x _) (ih l _ y)

/-- Two occurrences of any selected variable can simultaneously take *any*
one of its original values, even if the instance has no global solution. -/
theorem equal_parent_pair (cc : CycleConsistent net D) {v} (t : SupportTree net v)
    (i j : t.Pos) {u a} (hi : t.label i = u) (hj : t.label j = u) (ha : (u,a) ∈ D) :
    ∃ s, t.Realizes D s ∧ s i = a ∧ s j = a := by
  obtain ⟨p,hp⟩ := t.occurrence_pair_extension cc.1 i j
  exact hp a a ((p.connects_reindex hi hj D a a).mp (cc.2 u a ha (p.reindex hi hj)))

end ZhukCSP.SupportTree
