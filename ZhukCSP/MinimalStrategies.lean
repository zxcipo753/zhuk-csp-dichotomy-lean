import ZhukCSP.CentralStrategies
import ZhukCSP.PCStrategyProjection

namespace ZhukCSP

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

/-- Refine a one-consistent PC reduction inside one smaller PC block.
The exclusions are on the algebras of the parent domains. -/
theorem pc_refine_at (old : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    {E} (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E)
    {u} {B : Set (DomainAt D u)} (ne : B.Nonempty) (pc : PCSubuniverse (w u) B)
    (sub : B ⊆ domainFiber D E u) (loops : LoopsMeet net u B) :
    ∃ F ⊆ E, StrategyReduction net D (fun v => PCSubuniverse (w v)) F ∧ domainFiber D F u ⊆ B := by
  let C := refineAt D E u B
  have hC (v) : PCSubuniverse (w v) (C v) := by
    by_cases e : v = u
    · subst v; simpa [C,refineAt_same sub] using pc
    · simpa [C,refineAt_other e] using seed.typed v
  have bound := enforce_refineAt_subset net sub
  refine ⟨_,bound.1,enforce_box_reduction C (fun _ t => ?_),bound.2⟩
  exact t.pc_box_projection old cl hw cf bf hC
    (t.refineAt_pairs old seed.subset seed.one seed.inhabited ne sub loops)

/-- PC clause of 9.2 at a cycle-consistent stage. -/
theorem extend_pc_block (cc : CycleConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)} (ne : B.Nonempty)
    (pc : PCSubuniverse (w u) B) :
    ∃ F ⊆ D, StrategyReduction net D (fun v => PCSubuniverse (w v)) F ∧ domainFiber D F u ⊆ B :=
  pc_refine_at cc.1 cl hw cf bf (.full cc.1 inh (fun v => pc_univ (w v))) ne pc
    (fun a _ => a.property) (cycle_loops_meet cc ne)

/-- The PC clause of 9.3 at a cycle-consistent parent, with minimality in
every original fiber and containment in the specified reduction. -/
theorem minimal_pc_strategy [Finite V] (cc : CycleConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    {E} (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E) :
    ∃ F ⊆ E, StrategyReduction net D (fun v => PCSubuniverse (w v)) F ∧ ∀ v, Minimal
      (fun B : Set (DomainAt D v) => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D F v) :=
  minimal_strategy_of_refinements seed fun _ h _ _ ne pc sub =>
    pc_refine_at cc.1 cl hw cf bf h ne pc sub (cycle_loops_meet cc ne)

/-- A minimal central strategy can be chosen inside any prescribed center
at one variable. -/
theorem minimal_strategy_in_center [Finite V] (cc : CycleConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)}
    (ne : B.Nonempty) (hc : IsCentral (w u) B) :
    ∃ F, StrategyReduction net D (fun v => IsCentral (w v)) F ∧ domainFiber D F u ⊆ B ∧
      ∀ v, Minimal (fun U : Set (DomainAt D v) => U.Nonempty ∧ IsCentral (w v) U) (domainFiber D F v) := by
  obtain ⟨E,_,seed,sub⟩ := extend_central_block cc cl hw inh ne hc
  obtain ⟨F,le,red,h⟩ := minimal_central_strategy cc cl hw seed
  exact ⟨F,red,fun _ ha => sub (le ha),h⟩

theorem minimal_strategy_in_pc_block [Finite V] (cc : CycleConsistent net D)
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)} (ne : B.Nonempty) (pc : PCSubuniverse (w u) B) :
    ∃ F, StrategyReduction net D (fun v => PCSubuniverse (w v)) F ∧ domainFiber D F u ⊆ B ∧
      ∀ v, Minimal (fun U : Set (DomainAt D v) => U.Nonempty ∧ PCSubuniverse (w v) U) (domainFiber D F v) := by
  obtain ⟨E,_,seed,sub⟩ := extend_pc_block cc cl hw cf bf inh ne pc
  obtain ⟨F,le,red,h⟩ := minimal_pc_strategy cc cl hw cf bf seed
  exact ⟨F,red,fun _ ha => sub (le ha),h⟩

end ZhukCSP
