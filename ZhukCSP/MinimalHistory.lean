import ZhukCSP.Theorem86

namespace ZhukCSP.StrategyStage

variable {J V A : Type} [Fintype A] {S F T : StrategyStage V A m}

/-- A history of coordinate-minimal steps. The algebra on a child is
required to be the restriction of the algebra on its parent. -/
inductive MinimalHistory : StrategyStage V A m → StrategyStage V A m → Prop
  | nil (S : StrategyStage V A m) : MinimalHistory S S
  | cons {S T F : StrategyStage V A m} (step : MinimalDomainStep S T.domains) (sub : T.Inside S)
      (tail : MinimalHistory T F) : MinimalHistory S F

theorem MinimalHistory.inside (p : MinimalHistory S F) : F.Inside S := by
  induction p with
  | nil T => exact Inside.refl T
  | cons _ incl _ ih => exact ih.trans incl

omit [Fintype A] in
theorem Inside.table_closed (sub : T.Inside S) {q : Table V A} (cl : q.CompatibleOn S.domains S.op) :
    q.CompatibleOn T.domains T.op := by
  intro x h
  let y (k : Fin (m+2)) (i : Fin q.arity) := domainIncl sub.subset _ (x k i)
  have eqn : (fun i => (T.op (q.scope i) (fun k => x k i)).val) =
      fun i => (S.op (q.scope i) (fun k => y k i)).val :=
    funext (fun i => congrArg Subtype.val (sub.hom _ () (fun k => x k i)))
  exact (congrArg (· ∈ q.rows) eqn).mpr (cl y h)

/-- The last solution witnesses inhabitation at every earlier stage.
Both conclusions of 8.6 therefore iterate on the actual network. -/
theorem MinimalHistory.inherits [Fintype V] {net : J → Table V A} (p : MinimalHistory S F)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) {s} (sol : NetworkSolution net F.domains s) :
    CycleConsistent net F.domains ∧ Irreducible net F.domains := by
  induction p with
  | nil => exact ⟨cc,irr⟩
  | cons step incl tail ih =>
    have h := zhuk_8_6 step cl cc irr ⟨fun v => tail.inside.subset (sol.1 v),sol.2⟩
    exact ih (fun r => incl.table_closed (cl r)) h.1 h.2 sol

theorem MinimalHistory.toPrefix [Fintype V] {net : J → Table V A} (p : MinimalHistory S F)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (one : OneConsistent net S.domains)
    {s} (sol : NetworkSolution net F.domains s) : Prefix (OneOn net) S F := by
  have head : S.OneOn net := ⟨one,fun v => ⟨s v,p.inside.subset (sol.1 v)⟩,cl⟩
  induction p with
  | nil => exact .nil _ head
  | cons red incl tail ih =>
    have mid := show NetworkSolution net _ s from ⟨fun v => tail.inside.subset (sol.1 v),sol.2⟩
    have atT := red.oneConsistent cl one mid
    have c := fun r => incl.table_closed (cl r)
    exact .cons head ⟨incl,red.kind,fun v => (red.minimal v).1.2⟩
      (ih c atT sol ⟨atT,fun v => ⟨_,mid.1 v⟩,c⟩)

end ZhukCSP.StrategyStage
