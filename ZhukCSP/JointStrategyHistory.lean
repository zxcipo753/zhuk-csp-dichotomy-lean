import ZhukCSP.ScopedJointStep

namespace ZhukCSP.StrategyStage

variable {V J L A : Type} [Fintype A] {O : Set V} [Fintype O] {N : J → Table V A}
    {U : L → Table V A} {P S T F : StrategyStage V A m}

theorem ProjectedPrefix.snoc {H : StrategyStage V A m → Prop} {R : Set (W → A)} {f : W → V} {B : Set W}
    (p : ProjectedPrefix H R f B S T) (e : Edge T F)
    (proj : e.kind = .linear → HiddenProjections R f B T F) (h : H F) :
    ProjectedPrefix H R f B S F := by
  induction p with
  | nil _ head => exact .cons head e proj (.nil _ h)
  | cons head edge cond _ ih => exact .cons head edge cond (ih e proj)

theorem MinimalHistory.rank_le [Fintype V] (p : MinimalHistory S T) {w} (hw : S.InducedBy w) :
    shapeRank (domainShapes T.domains) ≤ shapeRank (domainShapes S.domains) := by
  induction p with
  | nil => exact le_rfl
  | cons r sub _ ih => exact (ih (sub.inducedBy hw)).trans (r.rank_le hw)

/-- The three histories in the extension of 9.9 have different starts and
different coordinate sets. Only the exterior history needs minimality. -/
structure JointHistory (N : J → Table V A) (U : L → Table V A) (O : Set V) [Fintype O]
    (P S T : StrategyStage V A m) : Prop where
  joint : Prefix (OneOn (Sum.elim N U)) P T
  projected : ProjectedPrefix (fun Z => Z.SubdirectAt id (assignmentRows U) ∧ Z.ClosedAt id (assignmentRows U))
    (assignmentRows U) id O S T
  exterior : MinimalHistory (onVars (Subtype.val : O → V) S) (onVars Subtype.val T)
  sat : ∃ s, NetworkSolution N T.domains s

theorem JointHistory.start (p : Prefix (OneOn (Sum.elim N U)) P S)
    (sd : S.SubdirectAt id (assignmentRows U)) (sat : ∃ s, NetworkSolution N S.domains s) :
    JointHistory N U O P S S :=
  ⟨p,.nil _ ⟨sd,tableSolutions_closed (fun k => p.last.2.2 (.inr k))⟩,.nil _,sat⟩

theorem JointHistory.snoc (h : JointHistory N U O P S T) (e : Edge T F)
    (project : e.kind = .linear → HiddenProjections (assignmentRows U) id O T F)
    (minO : (onVars (Subtype.val : O → V) T).MinimalDomainStep (variableDomains Subtype.val F.domains))
    (one : OneConsistent (Sum.elim N U) F.domains) (sd : F.SubdirectAt id (assignmentRows U))
    (sat : ∃ s, NetworkSolution N F.domains s) : JointHistory N U O P S F := by
  obtain ⟨s,hs⟩ := sat
  have cl (r) := e.toInside.table_closed (h.joint.last.2.2 r)
  exact ⟨h.joint.snoc e ⟨one,fun v => ⟨_,hs.1 v⟩,cl⟩,
    h.projected.snoc e project ⟨sd,tableSolutions_closed (fun j => cl (.inr j))⟩,
    h.exterior.snoc minO (e.toInside.onVars _),s,hs⟩

theorem JointHistory.exterior_rank (h : JointHistory N U O P S T) {w} (hw : S.InducedBy w) :
    shapeRank (domainShapes (variableDomains (Subtype.val : O → V) T.domains)) ≤
      shapeRank (domainShapes (variableDomains (Subtype.val : O → V) S.domains)) :=
  h.exterior.rank_le (onVars_induced _ hw)

theorem JointHistory.glue (h : JointHistory N U O P S T)
    (extCols : ∀ r i, (N r).scope i ∈ O) {I : Set V} (intCols : ∀ r i, (U r).scope i ∈ I)
    (single : ∀ v ∈ O, v ∈ I → Subsingleton (DomainAt T.domains v)) :
    ∃ z, NetworkSolution (Sum.elim N U) T.domains z := by
  classical
  obtain ⟨s,hs⟩ := h.sat
  obtain ⟨t,ht,fit⟩ := h.projected.toPrefix.last.1.1
  let z (v : V) := if v ∈ O then s v else t v
  have left (v) (hv : v ∈ O) : z v = s v := ite_eq_left hv
  have right (v) (hv : v ∈ I) : z v = t v := by
    by_cases mem : v ∈ O
    · exact (left v mem).trans (congrArg Subtype.val ((single v mem hv).elim ⟨s v,hs.1 v⟩ ⟨t v,fit v⟩))
    · exact ite_eq_right mem
  refine ⟨z,fun v => ?_,fun r => ?_⟩
  · dsimp [z]; split <;> first | exact hs.1 v | exact fit v
  · cases r with
    | inl j => exact (congrArg (· ∈ (N j).rows) (funext (fun i => left _ (extCols j i)))).mpr (hs.2 j)
    | inr j => exact (congrArg (· ∈ (U j).rows) (funext (fun i => right _ (intCols j i)))).mpr (ht j)

end ZhukCSP.StrategyStage
