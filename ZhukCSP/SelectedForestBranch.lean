import ZhukCSP.ClassForestWitnesses

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}
    (P : DividingClassProblem N S) (F : ScopedSelection N S.domains S.op)
    (T : ScopedSelection (P.forest F).child (P.forest F).domains (P.forest F).map.stage.op)

noncomputable def selectedForest : CompatibleCover N S :=
  ⟨(P.forest F).Vars,T.Index,(P.forest F).finiteVars,T.finite,T.table,(P.forest F).domains,
    (P.forest F).map.comp T.cover,fun k => T.compatible k⟩

/-- Repair a weakened auxiliary row by refilling its entire tree through
the unchanged root. All other branches keep their anchor pins. This places
the last dividing occurrence inside the required tree. -/
theorem repair_one_tree {q : P.Q} (k : T.Index) {y} {b : ((P.member F).branch P.trees P.closed y).Rows}
    (loc : T.origin k = .inr ⟨y,b⟩) (x : DomainAssignment (P.forest F).domains)
    (bx : P.inParent (P.selectedForest F T) x) (px : ∀ v, P.pinned (P.selectedForest F T) q x v)
    (rest : ∀ l, l ≠ k → (T.table l).Satisfied x.values) :
    let W := P.selectedForest F T
    ∃ a ∈ tableSolutions W.child W.domains, P.inParent W a ∧ ∀ v : W.Vars, v.1 ≠ y → P.pinned W q a v := by
  classical
  intro W
  let K := P.member F
  let G := P.forest F
  let root := K.forestRoot P.trees
  have parent (v) : (G.map.parent v,(x v).val) ∈ P.parent := (mem_boxDomains (G.map.domainEquiv v (x v))).mpr (bx v)
  have hy : (y,(x (root y)).val) ∈ P.parent := (congrArg (fun u => (u,(x (root y)).val) ∈ P.parent)
    (K.forestRoot_name P.trees y)).mp (parent _)
  obtain ⟨s,valid,atRoot⟩ := (P.trees y).fill_root P.one hy
  let piece (j : V) : (P.trees j).Pos → A := if e : y=j then e ▸ s else fun p => (x ⟨j,p⟩).val
  have atY : piece y = s := dite_eq_left rfl
  have away (j) (h : j ≠ y) : piece j = fun p => (x ⟨j,p⟩).val := dite_eq_right (Ne.symm h)
  have mem (v : G.Vars) : (G.map.parent v,piece v.1 v.2) ∈ P.parent := by
    obtain ⟨j,p⟩ := v
    by_cases e : j=y
    · subst j; change (_,piece y p) ∈ _; rw [atY]; exact SupportTree.mem_of_realizes valid p
    · change (_,piece j p) ∈ _; rw [away j e]; exact parent _
  let a : DomainAssignment G.domains := fun v => ⟨piece v.1 v.2,(G.map.domain _ _).mpr ((Finset.filter_subset ..) (mem v))⟩
  have roots (j) : a.values (root j) = x.values (root j) := by
    change piece j (P.trees j).root = _
    by_cases e : j=y
    · subst j; rw [atY]; exact atRoot
    · rw [away j e]; rfl
  refine ⟨a,?_,fun v => (mem_boxDomains (G.map.domainEquiv v (a v))).mp (mem v),?_⟩
  · intro l
    cases origin : T.origin l with
    | inl j =>
      have agree : ∀ i : Fin (G.child (T.origin l)).arity,
          a.values ((G.child (T.origin l)).scope i) = x.values ((G.child (T.origin l)).scope i) := by
        rw [origin]; exact fun i => roots _
      exact (congrArg (· ∈ (T.table l).rows) (funext agree)).mpr (rest l (by rintro rfl; simp [origin] at loc))
    | inr p =>
      obtain ⟨j,c⟩ := p
      by_cases eqn : j=y
      · subst j
        apply ((G.child (T.origin l)).mem_onScope _ _).mpr
        apply T.includes l
        change (G.child (T.origin l)).Satisfied a.values
        rw [origin]
        change ((K.branch P.trees P.closed y).child c).Satisfied (piece y)
        rw [atY]
        exact (K.branch_solution _ _ y _ (Finset.filter_subset ..) _ (SupportTree.mem_of_realizes valid)).mpr valid c
      · have agrees : ∀ i : Fin (G.child (T.origin l)).arity,
            a.values ((G.child (T.origin l)).scope i) = x.values ((G.child (T.origin l)).scope i) := by
          rw [origin]; exact fun i => congrFun (away j eqn) _
        exact (congrArg (· ∈ (T.table l).rows) (funext agrees)).mpr (rest l (fun e => eqn (congrArg Sigma.fst
          (Sum.inr.inj (origin.symm.trans ((congrArg T.origin e).trans loc))))))
  · intro v out
    change G.map.parent v=P.z → P.key (piece v.1 v.2)=q
    rw [away v.1 out]; exact px v

end ZhukCSP.Simplified.DividingClassProblem
