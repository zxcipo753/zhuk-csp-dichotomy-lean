import ZhukCSP.RankedCornerDescent

namespace ZhukCSP.StrategyStage

variable {J V A : Type} [Fintype J] [Fintype V] [Fintype A] {S T : StrategyStage V A m}

/-- The parallelogram conclusion of 9.8 using the 9.7 statements at
ranks up to the terminal rank. A single exterior assignment satisfying
all strict compatible weakenings on the original scope suffices. -/
theorem crucial_row_rectangular_of_ranked_safety (q : Table V A) (N : J → Table V A)
    (inj : Function.Injective q.scope) (cc : CycleConsistent (Option.elim' q N) S.domains)
    (irr : Irreducible (Option.elim' q N) S.domains) {w} (uniform : S.InducedBy w)
    (safe : SafeRestrictionBelow A m (shapeRank (domainShapes T.domains) + 1))
    (p : Prefix (OneOn (Option.elim' q N)) S T) (hist : MinimalHistory S T)
    (bad : ¬ ∃ s, NetworkSolution (Option.elim' q N) T.domains s)
    {s} (fit : InDomain s T.domains) (other : ∀ j, (N j).Satisfied s)
    (all : (q.cover S.op).Satisfied s) :
    ∀ cut, q.cornerRowsAt S.domains cut = q.typedRows S.domains := by
  classical
  let a : q.Local S.domains := fun i => ⟨s _,hist.inside.subset (fit _)⟩
  have covers := (q.mem_onScope _ a).mp all
  intro cut
  cases isEmpty_or_nonempty (Fin q.arity) with
  | inl empty =>
    apply Set.Subset.antisymm _ (cornerExtension_contains ..)
    rintro z ⟨y,_,hy,_⟩; exact Subsingleton.elim y z ▸ hy
  | inr inhabited =>
    by_contra fail
    have lt : q.typedRows S.domains ⊂ q.cornerRowsAt S.domains cut :=
      lt_of_le_of_ne (cornerExtension_contains ..) (Ne.symm fail)
    have hit := covers _ (q.corner_closed cut (p.first.2.2 none)) lt
    have sol : NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) T.domains s :=
      ⟨fit,fun k => by cases k with
        | none => exact (q.mem_onScope _ a).mpr hit
        | some j => exact other j⟩
    exact bad (single_table_corner_descent q N cut inj (Classical.choice inhabited) cc irr uniform safe
      p hist (Nat.lt_succ_self _) sol)

/-- The rank step for Theorem 9.8. The all-weaker assignment satisfies the
strict same-scope weakenings and each one-column deletion. These deletions
are needed to exclude dummy variables. The conclusion is on the original
relation before the strategy restricts its domains. -/
theorem zhuk_9_8_of_ranked_safety (q : Table V A) (N : J → Table V A)
    (inj : Function.Injective q.scope) (cc : CycleConsistent (Option.elim' q N) S.domains)
    (irr : Irreducible (Option.elim' q N) S.domains) {w} (uniform : S.InducedBy w)
    (safe : SafeRestrictionBelow A m (shapeRank (domainShapes T.domains) + 1))
    (p : Prefix (OneOn (Option.elim' q N)) S T) (hist : MinimalHistory S T)
    (bad : ¬ ∃ s, NetworkSolution (Option.elim' q N) T.domains s)
    {s} (fit : InDomain s T.domains) (other : ∀ j, (N j).Satisfied s)
    (all : (q.cover S.op).Satisfied s)
    (deletions : ∀ i : Fin q.arity, ∃ y ∈ q.typedRows S.domains, ∀ j, j ≠ i → (y j).val = s (q.scope j)) :
    let R := q.typedRows S.domains
    let M := singleAlg (piOp (fun i => S.op (q.scope i)))
    IsLeast {Q | IsSubuniverse M Q ∧ R ⊂ Q} (relationCover M R) ∧
      (∀ i, ∃ x ∈ R, ∃ y ∉ R, ∀ j, j ≠ i → x j = y j) ∧ ∀ cut, cornerExtension cut R = R := by
  let a : q.Local S.domains := fun i => ⟨s _,hist.inside.subset (fit _)⟩
  have miss : a ∉ q.typedRows S.domains := fun h => bad ⟨s,fit,fun k => by
    cases k with | none => exact h | some j => exact other j⟩
  refine ⟨critical_relation_cover ⟨a,(q.mem_onScope _ a).mp all,miss⟩,fun i => ?_,
    crucial_row_rectangular_of_ranked_safety q N inj cc irr uniform safe p hist bad fit other all⟩
  obtain ⟨x,hx,e⟩ := deletions i
  exact ⟨x,hx,a,miss,fun j hj => Subtype.ext (e j hj)⟩

end ZhukCSP.StrategyStage
