import ZhukCSP.SelectedTreeIncidence
import ZhukCSP.LinearMemberAnchor

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V A J : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}

/-- Localize the obstruction for a particular parent row at the class of
its own weakened assignment. A single missing member at this class suffices.
A retained core occurrence uses its member's route. A tree occurrence
uses a last pin in the same branch. -/
theorem original_class_incidence (P : DividingClassProblem N S) (r : J) (j : Fin (N r).arity)
    (x : DomainAssignment S.domains) (bx : ∀ v, x v ∈ (P.B v).elts)
    (rest : ∀ k, k ≠ r → (N k).Satisfied x.values) (weak : ((N r).cover S.op).Satisfied x.values)
    (F : ScopedSelection N S.domains S.op)
    (absent : ¬ ∃ y ∈ P.box (P.key (x P.z).val), y ∈ tableSolutions F.core S.domains)
    (R : RectangularIncidences F.core S.domains S.op) (sd : SolutionsSubdirect F.core S.domains)
    (lin : ∀ k i, LinearEquality (factorOfCongruence (domainAlg S.special ((F.core k).scope i)) (R.con k ((F.core k).scope i))).target)
    (isLin : P.kind=.linear) (paths : ∀ k i, BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v))
      P.sigma (R.con k ((F.core k).scope i)))
    (H : RectangularIncidences N S.domains S.op) (ir : ∀ k i, IrreducibleCongruence (H.con k ((N k).scope i))) :
    LinearEquality (factorOfCongruence (domainAlg S.special _) (H.con r ((N r).scope j))).target ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) P.sigma (H.con r ((N r).scope j)) := by
  classical
  let G := P.forest F
  let q := P.key (x P.z).val
  let box : Set (DomainAssignment G.domains) := {y | ∀ v, (G.map.parent v,(y v).val) ∈ P.top q}
  let a : DomainAssignment G.domains := fun v => (G.map.domainEquiv v).symm (x (G.map.parent v))
  have ba : a ∈ box := fun v => (Synchronized.mem_anchorBox P.z P.key _ _).mpr
    ⟨(mem_boxDomains (x _)).mpr (bx _),fun h => congrArg (fun u => P.key (x u).val) h⟩
  let _ := G.finiteVars; let _ := Fintype.ofFinite G.Vars
  obtain ⟨T,cr⟩ := select_scoped_crucial (P.forest_normal F) G.closed (box := box) ⟨a,ba⟩
    (fun ⟨y,by',sol⟩ => absent (P.forest_to_bottom F q y.values by' sol))
  obtain ⟨k,failed⟩ := Classical.not_forall.mp (fun rows => cr.1 ⟨a,ba,rows⟩)
  have originBad : ¬ (G.child (T.origin k)).Satisfied a.values := fun h =>
    failed (((G.child _).mem_onScope _ _).mpr (T.includes k h))
  let W := P.selectedForest F T
  cases loc : T.origin k with
  | inl s =>
    change F.Index at s
    rw [loc] at originBad
    have root : a.values ∘ (P.member F).forestRoot P.trees = x.values :=
      funext (fun v => congrArg x.values ((P.member F).forestRoot_name P.trees v))
    have miss : (N (F.origin s)).view x ∉ F.rel s := by
      intro h
      apply originBad
      change (F.core s).Satisfied (a.values ∘ (P.member F).forestRoot P.trees)
      apply (congrArg (F.core s).Satisfied root).mpr
      exact ((F.table s).essential_rows S.domains (P.distinct (F.origin s)) ((F.table s).view x)).mpr
        (((N _).mem_onScope _ _).mpr h)
    have e : F.origin s = r := Classical.byContradiction (fun ne => miss (F.includes s (rest _ ne)))
    subst r
    have eqn : F.rel s = (N (F.origin s)).typedRows S.domains := by
      by_contra ne
      exact miss (((N _).mem_onScope _ _).mp weak _ (F.closed s) (lt_of_le_of_ne (F.includes s) (Ne.symm ne)))
    let o := F.coreOrigin P.distinct P.ambient s
    obtain ⟨i,rfl⟩ := o.hits_essential ((F.core_pull P.distinct P.ambient s).trans eqn) j (P.essential _ j)
    have tr := F.coreIncidence P.distinct P.ambient R H s eqn i
    change LinearEquality (factorOfCongruence (domainAlg S.special _) (H.con (F.origin s) ((F.core s).scope i))).target ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) P.sigma (H.con (F.origin s) ((F.core s).scope i))
    rw [← tr]; exact ⟨lin s i,paths s i⟩
  | inr p =>
    obtain ⟨y,b⟩ := p
    obtain ⟨o,rfl,cols,eqn,port⟩ := retained_at_failed_row W P.distinct (fun k => P.forest_normal F (T.origin k)) r x rest weak k failed
    obtain ⟨i,rfl⟩ := port j (P.essential _ j)
    exact P.tree_incidence F T sd isLin (x P.z) (bx P.z) cr k loc o cols eqn H ir i

end ZhukCSP.Simplified.DividingClassProblem
