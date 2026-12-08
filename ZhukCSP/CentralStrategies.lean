import ZhukCSP.CentralFamilies
import ZhukCSP.StrategyRefinement

namespace ZhukCSP

variable {J : Type} [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

theorem SupportTree.central_box_projection (old : OneConsistent net D)
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    {C : ∀ v, Set (DomainAt D v)} (hc : ∀ v, IsCentral (w v) (C v))
    {v} (t : SupportTree net v) (pairs : ∀ i j, ∃ s : t.relation D,
      s.val i ∈ C (t.label i) ∧ s.val j ∈ C (t.label j)) :
    let U := coord t.root t.label_root '' t.box C
    U.Nonempty ∧ IsCentral (w v) U := by
  classical
  let := Fintype.ofFinite t.Pos
  let : Nonempty t.Pos := ⟨t.root⟩
  let op := subOp (t.relation_closed cl)
  have special := t.realization_special cl hw
  have hom (p : t.Pos) := t.coord_hom cl p rfl
  obtain ⟨s,hs⟩ := central_family_hit (fun p => hc (t.label p)) hom pairs
  have hit : (t.box C).Nonempty := ⟨s,hs⟩
  have hbox : IsCentral op (t.box C) := central_finite_inter special
    (C := fun p => (coord p rfl) ⁻¹' C (t.label p))
    (fun p => central_preimage special (hom p) (t.coord_onto old p rfl) (hc (t.label p))) hit
  exact ⟨hit.image _,central_image_onto (hw v) (t.coord_hom cl t.root t.label_root)
    (t.coord_onto old t.root t.label_root) hbox hit⟩

variable [Fintype J]

/-- Refine an existing one-consistent central box at one coordinate. The
walk test is on the parent domains and does not assume the smaller box is
cycle-consistent. -/
theorem central_refine_at (old : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) {E} (seed : StrategyReduction net D (fun v => IsCentral (w v)) E)
    {u} {B : Set (DomainAt D u)} (hb : B.Nonempty) (hc : IsCentral (w u) B)
    (sub : B ⊆ domainFiber D E u) (loops : LoopsMeet net u B) :
    ∃ F ⊆ E, StrategyReduction net D (fun v => IsCentral (w v)) F ∧ domainFiber D F u ⊆ B := by
  let C := refineAt D E u B
  have hC (v) : IsCentral (w v) (C v) := by
    by_cases e : v = u
    · subst v; simpa [C,refineAt_same sub] using hc
    · simpa [C,refineAt_other e] using seed.typed v
  have bound := enforce_refineAt_subset net sub
  refine ⟨_,bound.1,enforce_box_reduction C (fun _ t => ?_),bound.2⟩
  exact t.central_box_projection old cl hw hC
    (t.refineAt_pairs old seed.subset seed.one seed.inhabited hb sub loops)

/-- Central clause of 9.2 at a cycle-consistent stage. -/
theorem extend_central_block (cc : CycleConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)}
    (hb : B.Nonempty) (hc : IsCentral (w u) B) :
    ∃ F ⊆ D, StrategyReduction net D (fun v => IsCentral (w v)) F ∧ domainFiber D F u ⊆ B := by
  have full (v) : IsCentral (w v) Set.univ := by
    obtain ⟨a,h⟩ := inh v; let : Nonempty (DomainAt D v) := ⟨⟨a,h⟩⟩
    exact central_univ (hw v)
  exact central_refine_at cc.1 cl hw (.full cc.1 inh full) hb hc (fun a _ => a.property)
    (cycle_loops_meet cc hb)

/-- The central clause of 9.3 at a cycle-consistent parent. Every output
domain is a minimal inhabited center of its original algebra. -/
theorem minimal_central_strategy [Finite V] (cc : CycleConsistent net D)
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v)) {E}
    (seed : StrategyReduction net D (fun v => IsCentral (w v)) E) :
    ∃ F ⊆ E, StrategyReduction net D (fun v => IsCentral (w v)) F ∧ ∀ v, Minimal
      (fun B : Set (DomainAt D v) => B.Nonempty ∧ IsCentral (w v) B) (domainFiber D F v) :=
  minimal_strategy_of_refinements seed fun _ h _ _ ne hc sub =>
    central_refine_at cc.1 cl hw h ne hc sub (cycle_loops_meet cc ne)

end ZhukCSP
