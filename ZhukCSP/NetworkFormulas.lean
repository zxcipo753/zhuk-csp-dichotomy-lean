import ZhukCSP.MinimalPathProjection

namespace ZhukCSP.StrategyStage

/-- Interpret the rows of each table by a finite formula. The same
occurrences interpret both the parent domains and their restriction. -/
structure NetworkFormulas (S : StrategyStage V A m) (net : J → Table W A) (parent : W → V) where
  body : J → OccurrenceFormula S
  port : ∀ r, Fin (net r).arity → (body r).Pos
  sort : ∀ r i, (body r).label (port r i) = parent ((net r).scope i)

namespace NetworkFormulas

variable {V A J W : Type} {S : StrategyStage V A m} {net : J → Table W A} {f : W → V}

structure Model (P : NetworkFormulas S net f) (D : Domains V A) (F : Domains W A) : Prop where
  dom : ∀ w a, (w,a) ∈ F ↔ (f w,a) ∈ D
  rows : ∀ r t, (net r).Valid F t ↔ (P.body r).Output D (P.port r) t

def direct {net : J → Table V A} (cl : ∀ r, (net r).CompatibleOn S.domains S.op) :
    NetworkFormulas S net id := ⟨fun r => .atom (net r) (cl r),fun _ => id,fun _ _ => rfl⟩

theorem direct_model {net : J → Table V A} (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (D : Domains V A) : (direct cl).Model D D := by
  refine ⟨fun _ _ => Iff.rfl,fun r t => ⟨fun h => ⟨t,(OccurrenceFormula.atom_holds (cl := cl r)).mpr h,fun _ => rfl⟩,?_⟩⟩
  rintro ⟨x,h,e⟩
  exact (funext e : x = t) ▸ (OccurrenceFormula.atom_holds (cl := cl r)).mp h

def edge (P : NetworkFormulas S net f) (r : J) (i j : Fin (net r).arity) :
    PathFormula S (f ((net r).scope i)) (f ((net r).scope j)) :=
  ⟨P.body r,P.port r i,P.port r j,P.sort r i,P.sort r j⟩

def path (P : NetworkFormulas S net f) {u : W} : {v : W} → Walk net u v → PathFormula S (f u) (f v)
  | _, .nil _ => .point _ _
  | _, .step r i j p => (path P p).join (P.edge r i j)
termination_by structural _ p => p

theorem edge_connects (P : NetworkFormulas S net f) (D : Domains V A) (r : J) (i j : Fin (net r).arity)
    (a b : A) : (P.edge r i j).Connects D a b ↔
      ∃ t, (P.body r).Output D (P.port r) t ∧ t i = a ∧ t j = b :=
  ⟨fun ⟨x,h,l,k⟩ => ⟨x ∘ P.port r,⟨x,h,fun _ => rfl⟩,l,k⟩,
    fun ⟨_,⟨x,h,e⟩,l,k⟩ => ⟨x,h,(e i).trans l,(e j).trans k⟩⟩

theorem path_correct (P : NetworkFormulas S net f) {D F} (M : P.Model D F)
    {u v} (p : Walk net u v) (a b : A) : (P.path p).Connects D a b ↔ p.Connects F a b := by
  induction p generalizing b with
  | nil => exact (PathFormula.point_connects D a b).trans (and_congr_right' (M.dom _ _).symm)
  | step r i j p ih =>
    rw [path,PathFormula.join_connects]
    constructor
    · rintro ⟨c,h,g⟩
      obtain ⟨t,ht,l,rfl⟩ := (P.edge_connects ..).mp g
      exact ⟨t,(M.rows _ _).mpr ht,l ▸ (ih c).mp h,rfl⟩
    · rintro ⟨t,ht,h,rfl⟩
      exact ⟨_,(ih _).mpr h,(P.edge_connects ..).mpr ⟨t,(M.rows _ _).mp ht,rfl,rfl⟩⟩

/-- A diagonal walk in the parent remains diagonal after the restriction.
Both copies of the endpoints are identified inside the occurrence formula. -/
theorem reduced_cycles [Fintype A] (P : NetworkFormulas S net f) {E D F} (red : MinimalDomainStep S E)
    (nk : red.kind ≠ .pc) (old : P.Model S.domains D) (newM : P.Model E F)
    (cc : CycleConsistent net D) (one : OneConsistent net F) {s} (sol : NetworkSolution net F s) :
    CycleConsistent net F := by
  refine ⟨one,fun u a ha p => (P.path_correct newM p a a).mp ?_⟩
  exact (P.path p).reduced_diagonal red nk
    (fun b hb => (P.path_correct old p b b).mpr (cc.2 u b ((old.dom _ _).mpr hb) p))
    ⟨s u,(P.path_correct newM p _ _).mpr (p.solution_connects sol)⟩ a ((newM.dom _ _).mp ha)

end NetworkFormulas
end ZhukCSP.StrategyStage
