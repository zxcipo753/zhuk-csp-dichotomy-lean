import ZhukCSP.CoverClassSpectra
import ZhukCSP.TreeCoverAtoms

namespace ZhukCSP.Table

variable {V A : Type} (q : Table V A)

noncomputable local instance : Fintype (Set.range q.scope) := Fintype.ofFinite _

noncomputable def nameEnumeration : Fin (Fintype.card (Set.range q.scope)) ≃ Set.range q.scope :=
  (Fintype.equivFin _).symm

noncomputable def nameIndex (j : Fin q.arity) := q.nameEnumeration.symm (⟨q.scope j,j,rfl⟩ : Set.range q.scope)

noncomputable def namePort (j : Fin (Fintype.card (Set.range q.scope))) := (q.nameEnumeration j).property.choose

theorem name_at (j) : q.scope (q.namePort j) = (q.nameEnumeration j).val := (q.nameEnumeration j).property.choose_spec

theorem index_name (j) : (q.nameEnumeration (q.nameIndex j)).val = q.scope j := congrArg Subtype.val
  (q.nameEnumeration.apply_symm_apply ⟨_,j,rfl⟩)

variable [Fintype A]

noncomputable def uniqueTable (D : Domains V A) :=
  q.projectOn D (Subtype.val ∘ q.nameEnumeration) q.namePort

theorem unique_injective (D) : Function.Injective (q.uniqueTable D).scope :=
  Subtype.val_injective.comp q.nameEnumeration.injective

theorem unique_mem (D : Domains V A) (u : Tuple A (Fintype.card (Set.range q.scope))) :
    u ∈ (q.uniqueTable D).rows ↔ ∃ t, q.Valid D t ∧ u = t ∘ q.namePort := by
  classical
  unfold uniqueTable projectOn
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem unique_solution (D : Domains V A) (s : V → A) (dom : ∀ v, (v,s v) ∈ D) :
    (q.uniqueTable D).Satisfied s ↔ q.Satisfied s := by
  classical
  constructor
  · intro row; obtain ⟨t,valid,eqn⟩ := (q.unique_mem D _).mp row
    have same : s ∘ q.scope = t := by
      funext j
      exact (congrArg s (q.index_name j)).symm.trans ((congrFun eqn (q.nameIndex j)).trans
        (valid.2.2 _ _ ((q.name_at _).trans (q.index_name j))))
    exact (congrArg (· ∈ q.rows) same).mpr valid.1
  · intro row
    exact (q.unique_mem D _).mpr ⟨s ∘ q.scope,⟨row,fun j => dom _,fun i j eqn => congrArg s eqn⟩,
      funext (fun j => congrArg s (q.name_at j).symm)⟩

theorem unique_closed {D : Domains V A} {w : ∀ v, Op (DomainAt D v) n} (cl : q.CompatibleOn D w) :
    (q.uniqueTable D).CompatibleOn D w := by
  classical
  intro x rows
  choose t valid eqn using fun k => (q.unique_mem D _).mp (rows k)
  let y (k : Fin n) (j : Fin q.arity) : DomainAt D (q.scope j) := ⟨t k j,(valid k).2.1 j⟩
  let z (j : Fin q.arity) := (w (q.scope j) (fun k => y k j)).val
  have zv : q.Valid D z := ⟨cl y (fun k => (valid k).1),fun j => (w _ _).property,
    fun i j e => Simplified.TreeAtom.op_values_congr w e (fun k => (valid k).2.2 i j e)⟩
  exact (q.unique_mem D _).mpr ⟨z,zv,funext (fun j =>
    Simplified.TreeAtom.op_values_congr w (q.name_at j).symm (fun k => congrFun (eqn k) j))⟩

end ZhukCSP.Table

namespace ZhukCSP.Simplified.CompatibleCover

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A} (F : CompatibleCover net S)

/-- Every compatible cover has a normalized representative with exactly
the same assignments and parent map, even for repeated variables in rows. -/
noncomputable def uniqueScopes : CompatibleCover net S where
  Vars := F.Vars
  Rows := F.Rows
  finiteVars := F.finiteVars
  finiteRows := F.finiteRows
  child r := (F.child r).uniqueTable F.domains
  domains := F.domains
  map := F.map.comp { parent := id
                      domain := fun _ _ => Iff.rfl
                      row := fun r => .weak r (F.child r).namePort (fun j => ((F.child r).name_at j).symm)
                        (fun _ _ h => h) (fun t h => (Table.valid_projectOn _ _ _ _ (fun j => ((F.child r).name_at j).symm) _).mpr ⟨t,h,rfl⟩) }
  closed r := (F.child r).unique_closed (F.closed r)

theorem unique_spectrum (u : V) (key : A → Q) :
    F.uniqueScopes.spectrum u key = F.spectrum u key := by
  ext d
  exact ⟨fun ⟨s,⟨dom,rows⟩,pin⟩ => ⟨s,⟨dom,fun r => ((F.child r).unique_solution _ s dom).mp (rows r)⟩,pin⟩,
    fun ⟨s,⟨dom,rows⟩,pin⟩ => ⟨s,⟨dom,fun r => ((F.child r).unique_solution _ s dom).mpr (rows r)⟩,pin⟩⟩

end ZhukCSP.Simplified.CompatibleCover
