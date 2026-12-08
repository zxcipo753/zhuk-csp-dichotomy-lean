import ZhukCSP.FailedClassMember
import ZhukCSP.RetainedDividingRoutes

namespace ZhukCSP.Simplified

variable {V A J : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {N : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

namespace ScopedSelection

variable (F : ScopedSelection N S.domains S.op) (di : ∀ r, Function.Injective (N r).scope)
    (live : ∀ v, ∃ a, (v,a) ∈ S.domains)

noncomputable def coreOrigin (k : F.Index) : (F.coreCover di live).map.Origin k where
  index := F.origin k
  columns j := ((F.table k).essentialEnumeration S.domains j).val
  scope _ := rfl
  rows t ht := (Table.valid_projectOn _ _ _ _ (fun _ => rfl) _).mpr
    ⟨t,Table.valid_onScope _ (F.includes k) ht,rfl⟩

omit [∀ v, Nonempty (DomainAt S.domains v)] in
theorem core_pull (k : F.Index) : (F.coreOrigin di live k).pulledRows = F.rel k := by
  ext x
  exact ((F.table k).essential_rows S.domains (di (F.origin k)) x).trans ((N _).mem_onScope _ _)

include di live in
theorem coreIncidence (R : RectangularIncidences F.core S.domains S.op)
    (H : RectangularIncidences N S.domains S.op) (k : F.Index) (same : F.rel k = (N (F.origin k)).typedRows S.domains)
    (j : Fin (F.core k).arity) : R.con k ((F.core k).scope j) = H.con (F.origin k) ((F.core k).scope j) := by
  let o := F.coreOrigin di live k
  have inj : Function.Injective o.columns := Subtype.val_injective.comp ((F.table k).essentialEnumeration _).injective
  apply congruence_ext_rel
  intro a b
  exact (R.shared k j a b).trans ((o.retained_shared inj ((F.core_pull di live k).trans same) j a b).trans
    (H.shared _ (o.columns j) a b).symm)

include di live in
omit [∀ v, Nonempty (DomainAt S.domains v)] in
theorem parent_route {u v} {σ : Congruence (singleAlg (S.op u))} {θ : Congruence (singleAlg (S.op v))}
    (p : BridgeRoute F.core (D := S.domains) (M := fun v => singleAlg (S.op v)) σ θ) :
    BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) σ θ := by
  obtain ⟨p,G,h⟩ := p
  obtain ⟨q,inc⟩ := (F.coreCover di live).map.parent_walk p
  exact ⟨q,G,fun a b g => h a b (inc _ _ g)⟩

end ScopedSelection

omit [Fintype V] [∀ v, Nonempty (DomainAt S.domains v)] in
/-- An original row whose all-weaker assignment fails in a covering has a
retained occurrence. This applies to one prescribed class, even when other
anchor classes remain feasible in that covering. -/
theorem retained_at_failed_row (F : CompatibleCover N S) (di : ∀ j, Function.Injective (N j).scope)
    (norm : ∀ k, Function.Injective (F.child k).scope) (r : J) (x : DomainAssignment S.domains)
    (rest : ∀ j, j ≠ r → (N j).Satisfied x.values) (weak : ((N r).cover S.op).Satisfied x.values)
    (k : F.Rows) (bad : ¬ (F.child k).Satisfied (x.values ∘ F.map.parent)) :
    ∃ o : F.map.Origin k, o.index = r ∧ Function.Injective o.columns ∧
      o.pulledRows = (N o.index).typedRows S.domains ∧
      ∀ j, (N o.index).essentialColumn S.domains j → ∃ i, o.columns i = j := by
  classical
  cases F.map.row k with
  | diagonal v names row =>
    have eqn : (x.values ∘ F.map.parent) ∘ (F.child k).scope = fun _ => (x v).val :=
      funext (fun j => congrArg x.values (names j))
    exact (bad ((congrArg (· ∈ (F.child k).rows) eqn).mpr (row _ (x v).property).1)).elim
  | weak j cols names cor valid =>
    let o : F.map.Origin k := ⟨j,cols,names,valid⟩
    have inj : Function.Injective o.columns := fun i l e => norm k (cor i l
      ((names i).trans ((congrArg (N j).scope e).trans (names l).symm)))
    have out := fun h => bad ((o.pulled_satisfied x).mp h)
    have le := o.contains_rows (di j)
    by_cases e : j=r
    · subst r
      have eqn : o.pulledRows = (N j).typedRows S.domains := by
        by_contra ne
        exact out (((N j).mem_onScope _ _).mp weak _ (o.pulled_closed (F.map.renamed_compatible k (F.closed k)))
          (lt_of_le_of_ne le (Ne.symm ne)))
      exact ⟨o,rfl,inj,eqn,o.hits_essential eqn⟩
    · exact (out (le (rest j e))).elim

end ZhukCSP.Simplified
