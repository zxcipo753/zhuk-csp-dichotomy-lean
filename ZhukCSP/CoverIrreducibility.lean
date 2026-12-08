import ZhukCSP.CoverProjection

namespace ZhukCSP.ExpandedCover

variable {J K V W A : Type} {net : J → Table V A} {D : Domains V A} {child : K → Table W A} {E : Domains W A}
  (F : ExpandedCover net D child E) [Fintype A]

theorem fragmented_of_trace (h : Fragmented F.trace) : Fragmented child := by
  obtain ⟨U,⟨_,hx,k,i,rfl⟩,⟨_,hy,l,j,rfl⟩,rows⟩ := h
  refine ⟨F.parent ⁻¹' U,⟨_,hx,k.val,i,rfl⟩,⟨_,hy,l.val,j,rfl⟩,fun r => ?_⟩
  by_cases hr : Nonempty (F.Origin r)
  · exact rows ⟨r,hr⟩
  · obtain ⟨v,hv,_⟩ := F.diagonal_of_no_origin r hr
    by_cases hu : v ∈ U
    · exact Or.inl (fun i => show F.parent ((child r).scope i) ∈ U from (hv i).symm ▸ hu)
    · exact Or.inr (fun i hi => hu ((hv i) ▸ (show F.parent ((child r).scope i) ∈ U from hi)))

/-- A trace walk can switch between any two copies of a parent variable at
the value already reached. Cycle consistency supplies the intervening walk. -/
theorem lift_trace_walk (cc : CycleConsistent net D) (nf : ¬ Fragmented child)
    {u v} (q : Walk F.trace u v) {a b} (hq : q.Connects D a b)
    {x y : W} (ex : F.parent x = u) (ey : F.parent y = v)
    (ox : Occurs child x) (oy : Occurs child y) : ConnectedValues child E (x,a) (y,b) := by
  induction q generalizing b y with
  | nil =>
    obtain ⟨p⟩ := walk_of_not_fragmented nf ox oy
    exact ⟨p,hq.1 ▸ F.same_parent_connects cc p (ex.trans ey.symm) (ex.symm ▸ hq.2)⟩
  | step k i j q ih =>
    obtain ⟨t,ht,hq,rfl⟩ := hq
    obtain ⟨p,hp⟩ := ih hq (y := (child k.val).scope i) rfl ⟨_,i,rfl⟩
    obtain ⟨r⟩ := walk_of_not_fragmented nf (show Occurs child ((child k.val).scope j) from ⟨_,j,rfl⟩) oy
    apply connectedValues_trans (b := ((child k.val).scope j,t j))
    · exact ⟨p.step k.val i j,t,F.trace_row k ht,hp,rfl⟩
    · exact ⟨r,F.same_parent_connects cc r ey.symm (ht.2.1 j)⟩

theorem parent_occurs_of_trace (nf : ¬ Fragmented child) (active : ∃ u, Occurs F.trace u)
    {x} (ox : Occurs child x) : Occurs F.trace (F.parent x) := by
  classical
  by_contra absent
  have constant {y} (p : Walk child x y) : F.parent y = F.parent x := by
    induction p with
    | nil => rfl
    | step k i j p ih =>
      by_cases hk : Nonempty (F.Origin k)
      · exact (absent ⟨⟨k,hk⟩,i,ih⟩).elim
      · obtain ⟨v,hv,_⟩ := F.diagonal_of_no_origin k hk
        exact (hv j).trans ((hv i).symm.trans ih)
  obtain ⟨_,k,i,rfl⟩ := active
  obtain ⟨p⟩ := walk_of_not_fragmented nf ox (show Occurs child ((child k.val).scope i) from ⟨_,i,rfl⟩)
  exact absent ⟨k,i,constant p⟩

theorem subdirect_of_trace (sd : SolutionsSubdirect F.trace D) : SolutionsSubdirect child E := by
  intro v a ha
  obtain ⟨s,h,e⟩ := sd _ a ((F.domain _ _).mp ha)
  exact ⟨_,F.trace_solution h,e⟩

/-- When the trace has no occurring variable, its only constraints are nullary.
Nonempty parent tables supply the unique empty tuple at these constraints. -/
theorem trace_subdirect_of_inactive (inactive : ¬ ∃ u, Occurs F.trace u)
    (dom : ∀ v, ∃ a, (v,a) ∈ D) (rows : ∀ r, ∃ t, (net r).Valid D t) :
    SolutionsSubdirect F.trace D := by
  classical
  intro v a ha
  let s (x : V) := if x = v then a else (dom x).choose
  refine ⟨s,⟨fun x => ?_,fun k => ?_⟩,by simp [s]⟩
  · by_cases e : x = v
    · subst x; simpa [s] using ha
    · simpa [s,e] using (dom x).choose_spec
  · let o := k.property.some
    obtain ⟨t,ht⟩ := rows o.index
    apply ((Table.valid_projectOn _ D _ _ o.scope _).mpr
      (show ∃ u, (net o.index).Valid D u ∧ s ∘ (F.trace k).scope = u ∘ o.columns from ?_)).1
    exact ⟨t,ht,funext (fun i => (inactive ⟨_,k,i,rfl⟩).elim)⟩

include F

theorem trichotomy [Fintype V] [Fintype K] (cc : CycleConsistent net D)
    (irr : Irreducible net D) (dom : ∀ v, ∃ a, (v,a) ∈ D) (rows : ∀ r, ∃ t, (net r).Valid D t) :
    Fragmented child ∨ InstanceLinked child E ∨ SolutionsSubdirect child E := by
  classical
  let : Fintype F.Origins := Fintype.ofFinite _
  by_cases nf : Fragmented child
  · exact Or.inl nf
  rcases irr V F.Origins F.trace D F.trace_projected with h | h | h
  · exact (nf (F.fragmented_of_trace h)).elim
  · by_cases active : ∃ u, Occurs F.trace u
    · refine Or.inr (Or.inl (fun x ox a b ha hb => ?_))
      obtain ⟨q,hq⟩ := h _ (F.parent_occurs_of_trace nf active ox) a b
        ((F.domain _ _).mp ha) ((F.domain _ _).mp hb)
      exact F.lift_trace_walk cc nf q hq rfl rfl ox ox
    · exact Or.inr (Or.inr (F.subdirect_of_trace (F.trace_subdirect_of_inactive active dom rows)))
  · exact Or.inr (Or.inr (F.subdirect_of_trace h))

/-- Irreducibility in Lemma 6.1. Local inhabitation handles isolated variables
and nullary tables, also permitted by the network representation. -/
theorem irreducible [Fintype V] (cc : CycleConsistent net D) (irr : Irreducible net D)
    (dom : ∀ v, ∃ a, (v,a) ∈ D) (rows : ∀ r, ∃ t, (net r).Valid D t) : Irreducible child E := by
  intro U L _ _ other H projected
  obtain ⟨G⟩ := projected_is_cover projected
  exact (F.comp G).trichotomy cc irr dom rows

theorem inherits_of_solution [Fintype V] (cc : CycleConsistent net D) (irr : Irreducible net D)
    {s} (h : NetworkSolution net D s) : CycleConsistent child E ∧ Irreducible child E :=
  ⟨F.cycleConsistent cc,F.irreducible cc irr (fun v => ⟨s v,h.1 v⟩)
    (fun r => ⟨_,h.2 r,fun _ => h.1 _,fun _ _ e => congrArg s e⟩)⟩

end ZhukCSP.ExpandedCover
