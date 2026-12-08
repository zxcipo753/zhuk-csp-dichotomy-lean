import ZhukCSP.MixedWalkPins

namespace ZhukCSP

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {S F : StrategyStage V A m}

theorem mixed_central_refine (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) {E}
    (seed : StrategyReduction net F.domains (fun v => IsCentral (F.op v)) E)
    {u} {B : Set (DomainAt F.domains u)} (ne : B.Nonempty) (hc : IsCentral (F.op u) B)
    (sub : B ⊆ domainFiber F.domains E u) :
    ∃ G ⊆ E, StrategyReduction net F.domains (fun v => IsCentral (F.op v)) G ∧ domainFiber F.domains G u ⊆ B :=
  central_refine_at path.last.1 path.last.2.2 F.special seed ne hc sub
    (mixed_loops_meet (K := .central) path cc (fun e => nomatch e) hc ne)

theorem mixed_pc_refine (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) (cf : ∀ v, CenterFree (F.op v))
    (bf : ∀ v, BinaryFree (singleAlg (F.op v))) {E}
    (seed : StrategyReduction net F.domains (fun v => PCSubuniverse (F.op v)) E)
    {u} {B : Set (DomainAt F.domains u)} (ne : B.Nonempty) (pc : PCSubuniverse (F.op u) B)
    (sub : B ⊆ domainFiber F.domains E u) :
    ∃ G ⊆ E, StrategyReduction net F.domains (fun v => PCSubuniverse (F.op v)) G ∧ domainFiber F.domains G u ⊆ B :=
  pc_refine_at path.last.1 path.last.2.2 F.special cf bf seed ne pc sub
    (mixed_loops_meet (K := .pc) path cc (fun e => nomatch e) pc ne)

/-- Minimal central reduction below a specified center at the last stage of
a mixed strategy (9.2–9.3). -/
theorem mixed_minimal_center [Finite V] (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) {u} {B : Set (DomainAt F.domains u)}
    (ne : B.Nonempty) (hc : IsCentral (F.op u) B) :
    ∃ G, StrategyReduction net F.domains (fun v => IsCentral (F.op v)) G ∧ domainFiber F.domains G u ⊆ B ∧
      ∀ v, Minimal (fun U : Set (DomainAt F.domains v) => U.Nonempty ∧ IsCentral (F.op v) U)
        (domainFiber F.domains G v) := by
  have all (v) : IsCentral (F.op v) Set.univ := by
    obtain ⟨a,ha⟩ := path.last.2.1 v
    let : Nonempty (DomainAt F.domains v) := ⟨⟨a,ha⟩⟩
    exact central_univ (F.special v)
  obtain ⟨E,_,seed,sub⟩ := mixed_central_refine path cc (.full path.last.1 path.last.2.1 all) ne hc
    (fun a _ => a.property)
  obtain ⟨G,le,h,minimal⟩ := minimal_strategy_of_refinements seed (fun _ red _ _ n c incl =>
    mixed_central_refine path cc red n c incl)
  exact ⟨G,h,fun _ ha => sub (le ha),minimal⟩

theorem mixed_minimal_pc [Finite V] (path : StrategyStage.Prefix (StrategyStage.OneOn net) S F)
    (cc : CycleConsistent net S.domains) (cf : ∀ v, CenterFree (F.op v)) (bf : ∀ v, BinaryFree (singleAlg (F.op v)))
    {u} {B : Set (DomainAt F.domains u)} (ne : B.Nonempty) (pc : PCSubuniverse (F.op u) B) :
    ∃ G, StrategyReduction net F.domains (fun v => PCSubuniverse (F.op v)) G ∧ domainFiber F.domains G u ⊆ B ∧
      ∀ v, Minimal (fun U : Set (DomainAt F.domains v) => U.Nonempty ∧ PCSubuniverse (F.op v) U)
        (domainFiber F.domains G v) := by
  obtain ⟨E,_,seed,sub⟩ := mixed_pc_refine path cc cf bf (.full path.last.1 path.last.2.1 (fun v => pc_univ (F.op v)))
    ne pc (fun a _ => a.property)
  obtain ⟨G,le,h,minimal⟩ := minimal_strategy_of_refinements seed (fun _ red _ _ n c incl =>
    mixed_pc_refine path cc cf bf red n c incl)
  exact ⟨G,h,fun _ ha => sub (le ha),minimal⟩

end ZhukCSP
