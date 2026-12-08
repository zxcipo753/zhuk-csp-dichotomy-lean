import ZhukCSP.ComponentReduction

namespace ZhukCSP

/-- A projected table retains its parent variables. Its rows are precisely
the projections of coherent, domain-valid parent rows. -/
noncomputable def Table.projectOn [Fintype A] (r : Table V A) (D : Domains V A)
    (scope : Fin n → V) (cols : Fin n → Fin r.arity) : Table V A := by
  classical exact ⟨n,scope,Finset.univ.filter (fun t => ∃ u, r.Valid D u ∧ t = u ∘ cols)⟩

theorem Table.valid_projectOn [Fintype A] (r : Table V A) (D : Domains V A)
    (s : Fin n → V) (c : Fin n → Fin r.arity) (sc : ∀ i, s i = r.scope (c i)) (t : Tuple A n) :
    (r.projectOn D s c).Valid D t ↔ ∃ u, r.Valid D u ∧ t = u ∘ c := by
  classical
  unfold projectOn Table.Valid
  dsimp only
  constructor
  · intro h; exact (Finset.mem_filter.mp h.1).2
  · rintro ⟨u,hu,rfl⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩,fun i => ?_,?_⟩
    · change (s i,u (c i)) ∈ D; rw [sc]; exact hu.2.1 _
    · intro i j e; exact hu.2.2 _ _ ((sc i).symm.trans (e.trans (sc j)))

theorem projected_is_cover {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {E : Domains W A} (h : ProjectedInstance net D child E) :
    Nonempty (ExpandedCover net D child E) := by
  classical
  obtain ⟨f,hd,rows⟩ := h; choose r c hs hr using rows
  exact ⟨⟨f,hd,fun k => .weak (r k) (c k) (hs k) (fun _ _ eqn => f.injective eqn)
    (fun t ht => (hr k _).mpr ⟨t,ht,rfl⟩)⟩⟩

/-- Two occurring variables in an unfragmented instance are joined by a walk. -/
theorem walk_of_not_fragmented {net : J → Table V A} (nf : ¬ Fragmented net)
    {u v : V} (hu : Occurs net u) (hv : Occurs net v) : Nonempty (Walk net u v) := by
  classical
  by_contra no
  let U := {z | Nonempty (Walk net u z)}
  apply nf
  refine ⟨U,⟨u,⟨.nil u⟩,hu⟩,⟨v,no,hv⟩,fun r => ?_⟩
  by_cases h : ∃ i, (net r).scope i ∈ U
  · obtain ⟨i,⟨p⟩⟩ := h
    exact Or.inl (fun j => ⟨.step r i j p⟩)
  · exact Or.inr (fun i hi => h ⟨i,hi⟩)

namespace ExpandedCover

variable {net : J → Table V A} {D : Domains V A} {child : K → Table W A} {E : Domains W A}
  (F : ExpandedCover net D child E)

/-- The child row is a weakening of a specified old row on selected columns. -/
structure Origin (k : K) where
  index : J
  columns : Fin (child k).arity → Fin (net index).arity
  scope : ∀ i, F.parent ((child k).scope i) = (net index).scope (columns i)
  rows : ∀ t, (net index).Valid D t → (child k).Valid E (t ∘ columns)

abbrev Origins := {k : K // Nonempty (F.Origin k)}

noncomputable def trace [Fintype A] (k : F.Origins) : Table V A :=
  let o := k.property.some
  (net o.index).projectOn D (F.parent ∘ (child k.val).scope) o.columns

theorem trace_projected [Fintype A] : ProjectedInstance net D F.trace D := by
  classical
  refine ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun k => ?_⟩
  let o := k.property.some
  exact ⟨o.index,o.columns,o.scope,fun t => Table.valid_projectOn _ D _ _ o.scope t⟩

theorem trace_row [Fintype A] (k : F.Origins) {t} (h : (F.trace k).Valid D t) :
    (child k.val).Valid E t := by
  let o := k.property.some
  obtain ⟨u,hu,rfl⟩ := (Table.valid_projectOn _ D _ _ o.scope _).mp h
  exact o.rows u hu

theorem diagonal_of_no_origin (k : K) (h : ¬ Nonempty (F.Origin k)) :
    ∃ v, (∀ i, F.parent ((child k).scope i) = v) ∧
      ∀ a, (v,a) ∈ D → (child k).Valid E (fun _ => a) := by
  cases F.row k with
  | weak r c sc _ rows => exact (h ⟨⟨r,c,sc,rows⟩⟩).elim
  | diagonal v sc rows => exact ⟨v,sc,rows⟩

theorem trace_solution [Fintype A] {s : V → A} (h : NetworkSolution F.trace D s) :
    NetworkSolution child E (s ∘ F.parent) := by
  classical
  refine ⟨fun v => (F.domain v _).mpr (h.1 _),fun k => ?_⟩
  by_cases o : Nonempty (F.Origin k)
  · let j : F.Origins := ⟨k,o⟩
    have ht : (F.trace j).Valid D (s ∘ (F.trace j).scope) :=
      ⟨h.2 j,fun _ => h.1 _,fun _ _ e => congrArg s e⟩
    exact (F.trace_row j ht).1
  · obtain ⟨v,sc,hr⟩ := F.diagonal_of_no_origin k o
    have eqn : (s ∘ F.parent) ∘ (child k).scope = fun _ => s v := funext (fun i => congrArg s (sc i))
    change (s ∘ F.parent) ∘ (child k).scope ∈ (child k).rows
    rw [eqn]; exact (hr _ (h.1 v)).1

theorem same_parent_connects (cc : CycleConsistent net D) {u v : W} (p : Walk child u v)
    (e : F.parent u = F.parent v) {a : A} (ha : (F.parent u,a) ∈ D) : p.Connects E a a := by
  obtain ⟨q,hq⟩ := F.parent_walk p
  exact hq a a ((Walk.connects_reindex q rfl e.symm ..).mp (cc.2 _ _ ha _))

end ExpandedCover
end ZhukCSP
