import ZhukCSP.StrategyRankDescent
import ZhukCSP.MinimalHistory
import ZhukCSP.Theorems92and93

namespace ZhukCSP

namespace StrategyStage

/-- The common template operation controls equal copies of a parent
domain, even if the reduction chooses different classes in those copies. -/
def InducedBy (S : StrategyStage V A m) (w : Op A (m+2)) :=
  ∀ v (x : Tuple (DomainAt S.domains v) (m+2)), (S.op v x).val = w (fun i => (x i).val)

theorem Inside.inducedBy {S T : StrategyStage V A m} (sub : T.Inside S) {w} (h : S.InducedBy w) :
    T.InducedBy w := fun v x => (congrArg Subtype.val (sub.hom v () x)).trans (h v _)

end StrategyStage

/-- The assertion of 9.7 at a specified parent rank, ranging over
networks with any finite sets of variables and constraints. -/
def SafeRestrictionAt (A : Type) [Fintype A] (m rank : Nat) : Prop :=
  ∀ {V J : Type} [Fintype V] [Fintype J] (net : J → Table V A) (S : StrategyStage V A m),
    shapeRank (domainShapes S.domains) = rank → ∀ {w}, S.InducedBy w →
    (∀ r, (net r).CompatibleOn S.domains S.op) → CycleConsistent net S.domains →
    Irreducible net S.domains → ∀ (K : StrategyKind (m+2)), K ≠ .linear →
    (K = .pc → PCStage S.op) → ∀ {E}, StrategyReduction net S.domains (fun v => K.Block (S.op v)) E →
    (∃ s, NetworkSolution net S.domains s) → ∃ s, NetworkSolution net E s

def SafeRestrictionBelow (A : Type) [Fintype A] (m bound : Nat) : Prop :=
  ∀ rank < bound, SafeRestrictionAt A m rank

namespace StrategyStage

variable {V A : Type} [Fintype A] {S : StrategyStage V A m} {E : Domains V A}

def MinimalDomainStep.of_nonlinear {K : StrategyKind (m+2)} (nl : K ≠ .linear)
    (eligible : K = .pc → PCStage S.op) (le : E ⊆ S.domains)
    (minE : ∀ v, Minimal (fun U => U.Nonempty ∧ K.Block (S.op v) U) (domainFiber S.domains E v)) :
    MinimalDomainStep S E where
  kind := K
  subset := le
  binaryFree := fun e => e.elim (fun k => (nl k).elim) (fun k => (eligible k).1)
  centerFree := fun e => (eligible e).2
  minimal := by cases K <;> first | exact minE | exact (nl rfl).elim

theorem MinimalDomainStep.solutions_subdirect [Fintype V] (red : MinimalDomainStep S E)
    {net : J → Table V A} (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (sd : SolutionsSubdirect net S.domains) {s} (sol : NetworkSolution net E s) :
    SolutionsSubdirect net E := by
  classical
  have hit : ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ domainFiber S.domains E v :=
    ⟨fun v => ⟨s v,red.subset (sol.1 v)⟩,sol.2,sol.1⟩
  have onto : CoordinateSubdirect (tableSolutions net S.domains) := fun v a => by
    obtain ⟨x,e⟩ := solution_eval_onto sd v a
    exact ⟨x.val,x.property,e⟩
  intro v a ha
  obtain ⟨x,h,pins,e⟩ := zhuk_8_5_relation S.special (tableSolutions_closed cl) onto red.binaryFree
    red.centerFree red.minimal hit v ⟨a,red.subset ha⟩ ha
  exact ⟨fun j => (x j).val,⟨pins,h⟩,congrArg Subtype.val e⟩

/-- The actual child algebras and their inclusion maps for continuing
a minimal history after constructing its new domain sets. -/
def MinimalDomainStep.stage (red : MinimalDomainStep S E) : StrategyStage V A m :=
  let closed v := StrategyKind.closed (S.special v).1.2.1
    (domainBlock_typed (S.special v).1.2.1 (red.minimal v).1.2 (red.minimal v).1.1)
  ⟨E,inducedOp red.subset closed,fun v => special_wnu_of_injective (domainIncl_hom red.subset closed v)
    (domainIncl_injective red.subset v) (S.special v)⟩

theorem MinimalDomainStep.stage_inside (red : MinimalDomainStep S E) : red.stage.Inside S :=
  ⟨red.subset,fun _ _ _ => rfl⟩

end StrategyStage
end ZhukCSP
