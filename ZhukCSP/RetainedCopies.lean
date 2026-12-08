import ZhukCSP.CoverDisagreement

namespace ZhukCSP

variable [Finite V] [Fintype A] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} {S : Set V}

/-- In a restored crucial network a variable of the specified original
copy survives whenever a diagonal assignment passes the other rows and
one can repair this row by changing only variables satisfying `P`. -/
theorem retained_copy_variable {rows : K → CopyRow J S D} {k₀ : K} {r : J} {b : Bool}
    (orig : rows k₀ = .original r b) {child : L → Table (CopyVar S) A}
    (G : ExpandedCover (fun k => (rows k).table net w) (copyDomains S D) child (copyDomains S D))
    (parent : G.parent = id) (bad : ¬ ∃ s, NetworkSolution child (copyDomains S E) s)
    (x : DomainAssignment D) (hx : InReduction E x)
    (rest : ∀ k, k ≠ k₀ → (rows k).diagonalTest net w x)
    (P : V → Prop) {t} (valid : (net r).Valid D t)
    (agree : ∀ i, ¬ P ((net r).scope i) → x.values ((net r).scope i) = t i) :
    ∃ v, Occurs net v ∧ P v ∧ Occurs child (copySide S b v) := by
  classical
  let lift := x.values ∘ copyParent S
  let keep (y : CopyVar S) := ∃ v, Occurs net v ∧ P v ∧ y = copySide S b v
  have rep : ∃ y, ((rows k₀).table net w).Valid (copyDomains S D) y ∧
      ∀ i, ¬ keep (((rows k₀).table net w).scope i) → lift (((rows k₀).table net w).scope i) = y i := by
    rw [orig]
    refine ⟨t,(net r).valid_renameSide S b valid,fun i no => ?_⟩
    exact (congrArg x.values (copyParent_side S b _)).trans
      (agree i fun h => no ⟨_,⟨r,i,rfl⟩,h,rfl⟩)
  obtain ⟨y,yd,fix⟩ := rep
  have fail : ¬ ∀ l, (child l).Satisfied (lift ∘ G.parent) := by
    intro all
    refine bad ⟨_,fun v => ?_,all⟩
    rw [parent]; exact mem_copyDomains.mpr (hx _)
  obtain ⟨l,j,i,scope,ne⟩ := G.detects_change (x := lift)
    (fun v => mem_copyDomains.mpr (x _).property)
    (fun k hk => (rows k).satisfied_diagonal net w x (rest k hk)) fail yd
  have h : keep (((rows k₀).table net w).scope i) :=
    Classical.byContradiction (fun no => ne (fix i no))
  obtain ⟨v,ov,pv,ev⟩ := h
  rw [parent] at scope
  exact ⟨v,ov,pv,l,j,scope.trans ev⟩

omit [Finite V] [Fintype A] in
/-- A tag assignment which preserves the retained side gives the overlap
of organisms required by the network form of Theorem 8.29. -/
theorem retained_copy_tag {S : Set V} {child : L → Table (CopyVar S) A}
    {P : V → Prop} {b : Bool} (occ : ∃ v, Occurs net v ∧ P v ∧ Occurs child (copySide S b v))
    {before : V → X} {after : CopyVar S → X}
    (same : ∀ v, Occurs net v → P v → Occurs child (copySide S b v) → before v = after (copySide S b v)) :
    ∃ u v, Occurs net u ∧ Occurs child v ∧ before u = after v := by
  obtain ⟨u,hu,hp,hs⟩ := occ
  exact ⟨u,_,hu,hs,same u hu hp hs⟩

end ZhukCSP
