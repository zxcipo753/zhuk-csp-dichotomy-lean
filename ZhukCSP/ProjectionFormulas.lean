import ZhukCSP.NetworkFormulas

namespace ZhukCSP.StrategyStage.NetworkFormulas

variable {V A J W : Type} {S : StrategyStage V A m} {net : J → Table W A} {f : W → V}

/-- Keep one visible value per variable and fresh private positions for
every table. Column equalities glue each table to its visible scope. -/
def allRows [Fintype W] [Fintype J] (P : NetworkFormulas S net f) : OccurrenceFormula S where
  Pos := W ⊕ ((r : J) × (P.body r).Pos)
  finite := inferInstance
  label := Sum.elim f (fun z => (P.body z.1).label z.2)
  rows := {x | ∀ r, (fun i => x (.inr ⟨r,i⟩)) ∈ (P.body r).rows ∧
    ∀ j, x (.inr ⟨r,P.port r j⟩) = x (.inl ((net r).scope j))}
  closed := fun s x h r => ⟨(P.body r).closed s (fun k i => x k (.inr ⟨r,i⟩)) (fun k => (h k r).1),
    fun i => OccurrenceFormula.op_value_eq (P.sort r i) (fun k => (h k r).2 i)⟩

theorem assignment_iff [Fintype W] [Fintype J] (P : NetworkFormulas S net f) {D F} (M : P.Model D F)
    (s : W → A) : NetworkSolution net F s ↔ P.allRows.Output D Sum.inl s := by
  constructor
  · intro h
    have row (r) : (P.body r).Output D (P.port r) (s ∘ (net r).scope) :=
      (M.rows _ _).mp ⟨h.2 r,fun _ => h.1 _,fun _ _ e => congrArg s e⟩
    choose z hz eqn using row
    exact ⟨Sum.elim s (fun p => z p.1 p.2),
      ⟨fun r => ⟨(hz r).1,eqn r⟩,Sum.rec (fun v => (M.dom _ _).mp (h.1 v)) (fun p => (hz p.1).2 p.2)⟩,
      fun _ => rfl⟩
  · rintro ⟨x,⟨h,d⟩,e⟩
    refine ⟨fun v => (M.dom _ _).mpr ((e v) ▸ d (.inl v)),fun r => ?_⟩
    exact ((M.rows _ _).mpr ⟨fun i => x (.inr ⟨r,i⟩),⟨(h r).1,fun i => d (.inr ⟨r,i⟩)⟩,
      fun i => ((h r).2 i).trans (e _)⟩).1

/-- A full projection onto one visible variable survives restriction
even when the private positions in individual tables have proper images. -/
theorem allRows_subdirect [Fintype W] [Fintype J] [Fintype A] (P : NetworkFormulas S net f)
    {E F} (red : MinimalDomainStep S E) (nk : red.kind ≠ .pc) (M : P.Model E F)
    (old : ∀ v a, (f v,a) ∈ S.domains → ∃ x, P.allRows.Holds S.domains x ∧ x (.inl v) = a)
    {s} (sol : NetworkSolution net F s) : SolutionsSubdirect net F := by
  obtain ⟨z,hz,_⟩ := (P.assignment_iff M s).mp sol
  intro v a ha
  let site (_ : Unit) : P.allRows.Pos := .inl v
  have full (b : Unit → A) (h : ∀ i, (P.allRows.label (site i),b i) ∈ S.domains) :
      P.allRows.Output S.domains site b := by
    obtain ⟨x,hx,e⟩ := old v _ (h ())
    exact ⟨x,hx,fun () => e⟩
  obtain ⟨x,hx,e⟩ := P.allRows.full_reduced red.subset nk (fun h => red.binaryFree (.inl h))
    red.minimal site full ⟨z,hz⟩ (fun _ => a) (fun _ => (M.dom _ _).mp ha)
  exact ⟨x ∘ Sum.inl,(P.assignment_iff M _).mpr ⟨x,hx,fun _ => rfl⟩,e ()⟩

end ZhukCSP.StrategyStage.NetworkFormulas
