import ZhukCSP.CrucialRowDescent

namespace ZhukCSP.StrategyStage

variable {J V A : Type} [Fintype J] [Fintype V] [Fintype A] {S T : StrategyStage V A m}

theorem crucial_row_nonlinear (q : Table V A) (N : J → Table V A) (cut : Set (Fin q.arity))
    (p : Prefix (OneOn (Option.elim' q N)) S T) (orig : CycleConsistent (Option.elim' q N) S.domains)
    (hist : MinimalHistory S T) {w} (uniform : T.InducedBy w) (pick : T.NonlinearChoice)
    (safe : SafeRestrictionAt A m (shapeRank (domainShapes T.domains)))
    (wc : CycleConsistent (Option.elim' (q.cornerTable S.domains cut) N) S.domains)
    (wi : Irreducible (Option.elim' (q.cornerTable S.domains cut) N) S.domains)
    {s} (sol : NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) T.domains s) :
    ∃ (E : Domains V A) (r : MinimalDomainStep T E), E ⊂ T.domains ∧
      r.kind ≠ .linear ∧ OneConsistent (Option.elim' q N) E ∧
      ∃ t, NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) E t := by
  classical
  let W := Option.elim' (q.cornerTable S.domains cut) N
  have closed (k : Option J) : (W k).CompatibleOn S.domains S.op := by
    cases k with
    | none => exact Table.compatible_onScope q (q.corner_closed cut (p.first.2.2 none))
    | some j => exact p.first.2.2 (some j)
  obtain ⟨K,nl,elig,u,B,ne,proper,block⟩ := pick
  obtain ⟨E,red,pin,mins⟩ := zhuk_9_2 p orig nl elig ne block
  let r := MinimalDomainStep.of_nonlinear nl elig red.subset mins
  have both := hist.inherits closed wc wi sol
  have cover := cornerTableCover q N cut (red.subset.trans hist.inside.subset)
  have redW : StrategyReduction W T.domains (fun v => K.Block (T.op v)) E :=
    ⟨red.subset,cover.oneConsistent red.one,red.inhabited,red.typed⟩
  exact ⟨E,r,strict_of_proper_pin red.subset proper pin,nl,red.one,
    safe W T rfl uniform (fun k => hist.inside.table_closed (closed k)) both.1 both.2 K nl elig redW ⟨s,sol⟩⟩

/-- Reverse a three-copy weakening of one table after a minimal strategy.
The recursion spends domain rank. Its only safe-restriction hypothesis
ranges up to and including the rank of the starting terminal domains. -/
theorem single_table_corner_descent (q : Table V A) (N : J → Table V A) (cut : Set (Fin q.arity))
    (inj : Function.Injective q.scope) (i₀ : Fin q.arity)
    (cc : CycleConsistent (Option.elim' q N) S.domains) (irr : Irreducible (Option.elim' q N) S.domains)
    {w} (uniform : S.InducedBy w) {bound} (safe : SafeRestrictionBelow A m bound)
    {T : StrategyStage V A m} (p : Prefix (OneOn (Option.elim' q N)) S T) (hist : MinimalHistory S T)
    (small : shapeRank (domainShapes T.domains) < bound) {s}
    (sol : NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) T.domains s) :
    ∃ z, NetworkSolution (Option.elim' q N) T.domains z := by
  classical
  obtain ⟨t,ht,_⟩ := p.last.1 _ (sol.1 (q.scope i₀)) none i₀ rfl
  by_cases all : ∀ v, Subsingleton (DomainAt T.domains v)
  · have e : s ∘ q.scope = t := funext fun i => congrArg Subtype.val
      ((all (q.scope i)).elim ⟨s _,sol.1 _⟩ ⟨t i,ht.2.1 i⟩)
    exact ⟨s,sol.1,fun k => by cases k with
      | none => exact (congrArg (· ∈ q.rows) e).mpr ht.1
      | some j => exact sol.2 (some j)⟩
  obtain ⟨u,nu⟩ := Classical.not_forall.mp all
  let _ : Nontrivial (DomainAt T.domains u) := not_subsingleton_iff_nontrivial.mp nu
  have advance : ∃ (E : Domains V A) (_ : MinimalDomainStep T E), E ⊂ T.domains ∧
      OneConsistent (Option.elim' q N) E ∧ ∃ z, NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) E z := by
    by_cases pick : T.NonlinearChoice
    · have cov := cornerTableCover q N cut (Finset.Subset.refl S.domains)
      have oldRows (k : Option J) : ∃ row, ((Option.elim' q N) k).Valid S.domains row := by
        cases k with
        | none => exact ⟨t,ht.1,fun j => hist.inside.subset (ht.2.1 j),ht.2.2⟩
        | some j => exact ⟨s ∘ (N j).scope,sol.2 (some j),fun _ => hist.inside.subset (sol.1 _),fun _ _ h => congrArg s h⟩
      obtain ⟨E,r,lt,_,one,present⟩ := crucial_row_nonlinear q N cut p cc hist (hist.inside.inducedBy uniform) pick (safe _ small)
        (cov.cycleConsistent cc) (cov.irreducible cc irr p.first.2.1 oldRows) sol
      exact ⟨E,r,lt,one,present⟩
    · obtain ⟨E,r,lt,_,one,present⟩ := crucial_row_linear q N cut inj i₀ p pick sol (u := u)
      exact ⟨E,r,lt,one,s,present⟩
  obtain ⟨E,r,lt,one,z,hz⟩ := advance
  have drop := r.strict_rank lt (hist.inside.inducedBy uniform)
  let e : Edge T r.stage := ⟨r.stage_inside,r.kind,fun v => (r.minimal v).1.2⟩
  have last : r.stage.OneOn (Option.elim' q N) :=
    ⟨one,fun v => ⟨_,hz.1 v⟩,fun k => r.stage_inside.table_closed (p.last.2.2 k)⟩
  obtain ⟨y,hy⟩ := single_table_corner_descent q N cut inj i₀ cc irr uniform safe (T := r.stage) (p.snoc e last)
    (hist.snoc r r.stage_inside) (drop.trans small) hz
  exact ⟨y,fun v => r.subset (hy.1 v),hy.2⟩
termination_by shapeRank (domainShapes T.domains)
decreasing_by exact drop

end ZhukCSP.StrategyStage
