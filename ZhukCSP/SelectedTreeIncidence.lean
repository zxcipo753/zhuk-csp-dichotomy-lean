import ZhukCSP.SelectedForestBranch
import ZhukCSP.LastPinBridgeRoute

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V A J : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A} (P : DividingClassProblem N S)
    (F : ScopedSelection N S.domains S.op)
    (T : ScopedSelection (P.forest F).child (P.forest F).domains (P.forest F).map.stage.op)

/-- A retained child in an auxiliary tree provides an original bridge
route through that very tree, for every essential incidence of its parent. -/
theorem tree_incidence (sd : SolutionsSubdirect F.core S.domains) (isLin : P.kind=.linear)
    (a : DomainAt S.domains P.z) (ba : a ∈ (P.B P.z).elts)
    (cr : CrucialRows T.table (P.forest F).domains (P.forest F).map.stage.op
      {x | ∀ v, ((P.forest F).map.parent v,(x v).val) ∈ P.top (P.key a.val)})
    (k : T.Index) {y} {b : ((P.member F).branch P.trees P.closed y).Rows} (loc : T.origin k = .inr ⟨y,b⟩)
    (o : (P.selectedForest F T).map.Origin k) (cols : Function.Injective o.columns)
    (same : o.pulledRows = (N o.index).typedRows S.domains)
    (H : RectangularIncidences N S.domains S.op) (ir : ∀ r i, IrreducibleCongruence (H.con r ((N r).scope i)))
    (i : Fin (T.table k).arity) :
    LinearEquality (factorOfCongruence (domainAlg S.special _) (H.con o.index ((N o.index).scope (o.columns i)))).target ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) P.sigma (H.con o.index ((N o.index).scope (o.columns i))) := by
  classical
  let W := P.selectedForest F T
  obtain ⟨x,top,rest,cov⟩ := cr.2 k
  have bx := (P.in_top (G := W) x).mp top
  obtain ⟨L,spot⟩ := P.last_occurrence W (P.key a.val) a ba rfl {u : W.Vars | u.1=y}
    (P.repair_one_tree F T k loc x bx.1 bx.2 rest)
    (fun ⟨s,hs,bs,ps⟩ => cr.1 ⟨s,(P.in_top (G := W) s).mpr ⟨bs,ps⟩,hs⟩)
  have copy (s : W.Vars → A) (sol : NetworkSolution (P.forest F).child (P.forest F).domains s) :
      NetworkSolution W.child W.domains s := T.cover.solution sol
  have sdW : SolutionsSubdirect W.child W.domains := by
    intro v c h; obtain ⟨s,sol,eqn⟩ := P.forest_sd F sd v c h; exact ⟨s,copy _ sol,eqn⟩
  have inside : ∀ j : Fin ((P.forest F).child (T.origin k)).arity, (((P.forest F).child (T.origin k)).scope j).1 = y := by
    rw [loc]; exact fun _ => rfl
  have rep (p : DomainAt W.domains ((T.table k).scope i)) : W.valueAt _ (o.scope i) p = o.columnEquiv i p :=
    Subtype.ext (W.valueAt_val _ (o.scope i) p)
  have eqn u v := (o.retained_shared cols same i u v).trans (H.shared _ (o.columns i) _ _).symm
  obtain ⟨p,ext⟩ := P.branch_path F sd L.atVar ((W.child k).scope i) (spot.trans (inside i).symm)
  obtain ⟨ty,route⟩ := L.route k i (o.scope i) (H.con o.index _) (ir _ _) sdW
    (o.copy_rectangle cols same i (H.rect _ (o.columns i))) (fun u v =>
      (eqn u v).trans (Iff.of_eq (congrArg₂ (H.con o.index _).r (rep u).symm (rep v).symm)))
    ⟨x,bx.1,bx.2,rest,cov⟩ ⟨p,fun c d h => by obtain ⟨s,sol,ec,ed⟩ := ext c d h; exact ⟨s,copy _ sol,ec,ed⟩⟩
  exact ⟨ty.mp isLin,route⟩

end ZhukCSP.Simplified.DividingClassProblem
