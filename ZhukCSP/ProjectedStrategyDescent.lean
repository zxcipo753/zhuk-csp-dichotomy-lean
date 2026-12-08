import ZhukCSP.Theorem826

namespace ZhukCSP.StrategyStage

variable {P V A : Type} {label : P → V} {R : Set (P → A)} {O : Set P}

/-- The hidden domains used in the linear branch of 9.9 are the individual
projections after the exposed coordinates have been restricted. -/
def HiddenProjections (R : Set (P → A)) (label : P → V) (O : Set P) (S T : StrategyStage V A m) :=
  ∀ i ∉ O, ∀ a, (label i,a) ∈ T.domains ↔
    ∃ x ∈ R, S.Fits label x ∧ (∀ j ∈ O, (label j,x j) ∈ T.domains) ∧ x i = a

theorem HiddenProjections.fits {S T : StrategyStage V A m} (proj : HiddenProjections R label O S T)
    {x : P → A} (hx : x ∈ R) (sx : S.Fits label x) (vis : ∀ j ∈ O, (label j,x j) ∈ T.domains) :
    T.Fits label x := by
  classical
  intro i
  by_cases h : i ∈ O
  · exact vis i h
  · exact (proj i h _).mpr ⟨x,hx,sx,vis,rfl⟩

/-- A prefix with the specified choice of hidden domains at every linear
step. Nonlinear steps have the usual four-type edge data. -/
inductive ProjectedPrefix [Finite A] (H : StrategyStage V A m → Prop)
    (R : Set (P → A)) (label : P → V) (O : Set P) : StrategyStage V A m → StrategyStage V A m → Prop
  | nil (S : StrategyStage V A m) (head : H S) : ProjectedPrefix H R label O S S
  | cons {S T F : StrategyStage V A m} (head : H S) (edge : Edge S T)
      (project : edge.kind = .linear → HiddenProjections R label O S T)
      (tail : ProjectedPrefix H R label O T F) : ProjectedPrefix H R label O S F

theorem ProjectedPrefix.toPrefix [Finite A] {H} {S F : StrategyStage V A m}
    (p : ProjectedPrefix H R label O S F) : Prefix H S F := by
  induction p with
  | nil S h => exact .nil S h
  | cons h e _ _ ih => exact .cons h e ih

/-- The induction over all intermediate stages in the linear branch
of 9.9. Once the old projected relation hits the final affine pins, its
hidden variables can be brought through every intermediate restriction. -/
theorem ProjectedPrefix.pinned_final [Fintype P] [Nonempty P] [Fintype A] {H} {S F : StrategyStage V A m}
    (p : ProjectedPrefix H R label O S F) (sd : ∀ T, H T → T.SubdirectAt label R)
    (cl : ∀ T, H T → T.ClosedAt label R) {L : StrategyKind (m+2)}
    {C : (i : O) → Set (DomainAt F.domains (label i.val))} (blocks : ∀ i, L.Block (F.op _) (C i))
    (old : ∃ x ∈ R, S.Fits label x ∧ F.Pinned label O C x) :
    ∃ y ∈ R, F.Fits label y ∧ F.Pinned label O C y := by
  classical
  induction p with
  | nil => exact old
  | cons head e proj tail ih =>
    apply ih blocks
    by_cases linear : e.kind = .linear
    · obtain ⟨x,hx,sx,pins⟩ := old
      refine ⟨x,hx,(proj linear).fits hx sx (fun j hj => ?_),pins⟩
      obtain ⟨a,_,eqn⟩ := pins ⟨j,hj⟩
      exact eqn ▸ tail.toPrefix.inside.subset a.property
    · exact zhuk_8_26 (cl _ head) sd head e tail.toPrefix (.inl linear) blocks old

end ZhukCSP.StrategyStage
