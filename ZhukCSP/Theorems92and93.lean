import ZhukCSP.BinaryStrategyRefinement
import ZhukCSP.MinimalStrongDescent

namespace ZhukCSP

variable {J : Type} [Fintype J] [Fintype A] [Finite V] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {S F : StrategyStage V A m}

/-- Theorem 9.3. Every given nonlinear one-consistent reduction at the
end of a mixed strategy contains a fiberwise minimal one of the same type. -/
theorem zhuk_9_3 (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) {K : StrategyKind (m+2)} (nl : K ≠ .linear)
    (eligible : K = .pc → PCStage F.op) {E}
    (seed : StrategyReduction net F.domains (fun v => K.Block (F.op v)) E) :
    ∃ G ⊆ E, StrategyReduction net F.domains (fun v => K.Block (F.op v)) G ∧
      ∀ v, Minimal (fun U => U.Nonempty ∧ K.Block (F.op v) U) (domainFiber F.domains G v) := by
  cases K with
  | linear => exact (nl rfl).elim
  | central =>
    exact minimal_strategy_of_refinements seed (fun _ red _ _ ne c sub =>
      mixed_central_refine path cc red ne c sub)
  | pc =>
    exact minimal_strategy_of_refinements seed (fun _ red _ _ ne c sub =>
      mixed_pc_refine path cc (eligible rfl).2 (eligible rfl).1 red ne c sub)
  | binary t =>
    obtain ⟨G,red,le,minG⟩ := minimal_binary_domain_box path.last.1 path.last.2.2 seed.typed
    refine ⟨G,?_,red,fun v => ⟨⟨(minG v).1.inhabited,(minG v).1⟩,fun {_} h sub => (minG v).2 h.2 sub⟩⟩
    rintro ⟨v,a⟩ h
    exact le v (a := ⟨a,red.subset h⟩) h

/-- Theorem 9.2 with the 9.3 minimality conclusion. A specified nonlinear
block can be reached at any variable of the final stage of a mixed prefix. -/
theorem zhuk_9_2 (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) {K : StrategyKind (m+2)} (nl : K ≠ .linear)
    (eligible : K = .pc → PCStage F.op) {u} {B : Set (DomainAt F.domains u)}
    (ne : B.Nonempty) (block : K.Block (F.op u) B) :
    ∃ E, StrategyReduction net F.domains (fun v => K.Block (F.op v)) E ∧
      domainFiber F.domains E u ⊆ B ∧
      ∀ v, Minimal (fun U => U.Nonempty ∧ K.Block (F.op v) U) (domainFiber F.domains E v) := by
  classical
  cases K with
  | linear => exact (nl rfl).elim
  | central => exact mixed_minimal_center path cc ne block
  | pc => exact mixed_minimal_pc path cc (eligible rfl).2 (eligible rfl).1 ne block
  | binary t =>
    let C := Function.update (fun v => (Set.univ : Set (DomainAt F.domains v))) u B
    have blocks (v) : BinaryBlock (singleAlg (F.op v)) t (C v) Set.univ := by
      by_cases eqn : v = u
      · subst v; simpa [C, StrategyKind.Block] using block
      · rw [show C v = Set.univ from Function.update_of_ne eqn ..]
        obtain ⟨a,ha⟩ := path.last.2.1 v
        exact full_binary_block t ⟨⟨a,ha⟩,trivial⟩ (fun _ _ _ => trivial)
    obtain ⟨E,red,le,minE⟩ := minimal_binary_domain_box path.last.1 path.last.2.2 blocks
    exact ⟨E,red,by simpa [C] using le u,
      fun v => ⟨⟨(minE v).1.inhabited,(minE v).1⟩,fun {_} h sub => (minE v).2 h.2 sub⟩⟩

end ZhukCSP
