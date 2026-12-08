import ZhukCSP.ProjectionFormulas
import ZhukCSP.CoverIrreducibility

namespace ZhukCSP

/-- Column choices are fixed before comparing the projected table at two
different domain restrictions. Private columns retain the parent domains. -/
structure ProjectedColumns (net : J → Table V A) (child : L → Table W A) where
  parent : W ↪ V
  origin : L → J
  cols : ∀ k, Fin (child k).arity → Fin (net (origin k)).arity
  scope : ∀ k i, parent ((child k).scope i) = (net (origin k)).scope (cols k i)

namespace ProjectedColumns

variable {J V A L W : Type} {net : J → Table V A} {child : L → Table W A}
variable (P : ProjectedColumns net child)

def Rows (D : Domains V A) (k : L) (t : Tuple A (child k).arity) :=
  ∃ u, (net (P.origin k)).Valid D u ∧ t = u ∘ P.cols k

noncomputable def domains [Fintype W] [Fintype A] (D : Domains V A) : Domains W A := by
  classical exact Finset.univ.filter (fun p => (P.parent p.1,p.2) ∈ D)

theorem domain_iff [Fintype W] [Fintype A] {D : Domains V A} {w a} :
    (w,a) ∈ P.domains D ↔ (P.parent w,a) ∈ D := by classical simp [domains]

noncomputable def tables [Fintype A] (D : Domains V A) (k : L) : Table W A := by
  classical exact ⟨(child k).arity,(child k).scope,Finset.univ.filter (P.Rows D k)⟩

theorem valid_tables [Fintype W] [Fintype A] (D : Domains V A) (k : L) (t : Tuple A (child k).arity) :
    (P.tables D k).Valid (P.domains D) t ↔ P.Rows D k t := by
  classical
  unfold tables Table.Valid
  dsimp only
  constructor
  · exact fun h => (Finset.mem_filter.mp h.1).2
  · intro h
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_,?_⟩
    · obtain ⟨u,hu,rfl⟩ := h; intro i
      apply P.domain_iff.mpr; rw [P.scope]; exact hu.2.1 _
    · obtain ⟨u,hu,rfl⟩ := h; intro i j e
      exact hu.2.2 _ _ ((P.scope k i).symm.trans ((congrArg P.parent e).trans (P.scope k j)))

theorem is_projected [Fintype W] [Fintype A] (D : Domains V A) :
    ProjectedInstance net D (P.tables D) (P.domains D) :=
  ⟨P.parent,fun _ _ => P.domain_iff,fun k => ⟨P.origin k,P.cols k,P.scope k,P.valid_tables D k⟩⟩

variable {S : StrategyStage V A m}

def formulas (cl : ∀ r, (net r).CompatibleOn S.domains S.op) : StrategyStage.NetworkFormulas S child P.parent :=
  ⟨fun k => .atom (net (P.origin k)) (cl _),P.cols,fun k i => (P.scope k i).symm⟩

theorem rows_iff (cl : ∀ r, (net r).CompatibleOn S.domains S.op) {D k t} :
    P.Rows D k t ↔ ((P.formulas cl).body k).Output D ((P.formulas cl).port k) t := by
  exact ⟨fun ⟨x,h,e⟩ => ⟨x,(StrategyStage.OccurrenceFormula.atom_holds (cl := cl _)).mpr h,
      fun i => (congrFun e i).symm⟩,
    fun ⟨x,h,e⟩ => ⟨x,(StrategyStage.OccurrenceFormula.atom_holds (cl := cl _)).mp h,(funext e).symm⟩⟩

theorem solution_rows {D : Domains V A} {s : W → A}
    (sol : ∀ k, P.Rows D k (s ∘ (child k).scope))
    (fit : ∀ w, (P.parent w,s w) ∈ D) [Fintype W] [Fintype L]
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) :
    (P.formulas cl).allRows.Output D Sum.inl s := by
  choose z hz eqn using fun k => (P.rows_iff cl).mp (sol k)
  exact ⟨Sum.elim s (fun q => z q.1 q.2),
    ⟨fun k => ⟨(hz k).1,eqn k⟩,Sum.rec fit (fun q => (hz q.1).2 q.2)⟩,fun _ => rfl⟩

end ProjectedColumns
end ZhukCSP
