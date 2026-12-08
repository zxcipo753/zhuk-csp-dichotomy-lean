import ZhukCSP.EssentialCrucialRows
import ZhukCSP.UniformCoverScopes
import ZhukCSP.CycleAlgebra

namespace ZhukCSP.Table

variable {V A : Type} [Fintype V] [Fintype A] (q : Table V A) (D : Domains V A)

/-- The strict finite enlargements used on raw input lists. The rows are
coherent on repeated names and are closed under the ambient operation. -/
def RawStrict (w : V → Op A m) (U : Finset (Tuple A q.arity)) :=
  (∀ t ∈ U, (∀ i, (q.scope i,t i) ∈ D) ∧ ∀ i j, q.scope i=q.scope j → t i=t j) ∧
  (∀ t, q.Valid D t → t ∈ U) ∧ (∃ t ∈ U, t ∉ q.rows) ∧
  (Table.mk q.arity q.scope U).ClosedRows w

def hitsRaw (w : V → Op A m) (x : DomainAssignment D) :=
  ∀ U, q.RawStrict D w U → x.values ∘ q.scope ∈ U

noncomputable def coreTable := (q.uniqueTable D).essentialTable D

omit [Fintype V] in
theorem core_assignment (x : DomainAssignment D) : (q.coreTable D).Satisfied x.values ↔ q.Satisfied x.values :=
  (((q.uniqueTable D).essential_rows D (q.unique_injective D) ((q.uniqueTable D).view x))).trans
    (q.unique_solution D x.values fun v => (x v).property)

/-- Pull any strict compatible relation on distinct names back to a finite
strict coherent enlargement on the original scope. Strictness is witnessed
by an actual in-domain assignment. -/
theorem raw_to_unique {w : V → Op A m} {u : ∀ v, Op (DomainAt D v) m}
    (law : ∀ v x, (u v x).val = w v (fun j => (x j).val))
    (live : ∀ v, ∃ a, (v,a) ∈ D) (x : DomainAssignment D) (h : q.hitsRaw D w x) :
    (((q.uniqueTable D).cover u).Satisfied x.values) := by
  classical
  let b := q.uniqueTable D
  apply (b.mem_onScope _ (b.view x)).mpr
  intro R cl lt
  let U := Finset.univ.filter (fun t : Tuple A q.arity => ∃ y : DomainAssignment D, b.view y ∈ R ∧ t=y.values ∘ q.scope)
  have mem (t) : t ∈ U ↔ ∃ y : DomainAssignment D, b.view y ∈ R ∧ t=y.values ∘ q.scope :=
    ⟨fun ht => (Finset.mem_filter.mp ht).2,fun e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  have eqView {y z : DomainAssignment D} (eqn : y.values ∘ q.scope = z.values ∘ q.scope) : b.view y=b.view z := by
    funext i; apply Subtype.ext
    exact (congrArg y.values (q.name_at i)).symm.trans ((congrFun eqn (q.namePort i)).trans (congrArg z.values (q.name_at i)))
  have strict : q.RawStrict D w U := by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht; obtain ⟨y,_,rfl⟩ := (mem t).mp ht
      exact ⟨fun i => (y _).property,fun i j e => congrArg y.values e⟩
    · intro t ht
      let y : b.Local D := fun i => ⟨t (q.namePort i),
        (congrArg (fun v => (v,t (q.namePort i)) ∈ D) (q.name_at i)).mp (ht.2.1 _)⟩
      obtain ⟨z,ez⟩ := b.view_onto (q.unique_injective D) live y
      refine (mem t).mpr ⟨z,lt.le (ez ▸ (q.unique_mem D _).mpr ⟨t,ht,rfl⟩),?_⟩
      funext j
      have atj := congrArg Subtype.val (congrFun ez (q.nameIndex j))
      exact (ht.2.2 j _ ((q.index_name j).symm.trans (q.name_at _).symm)).trans
        (atj.symm.trans (congrArg z.values (q.index_name j)))
    · obtain ⟨_,t,ht,out⟩ := Set.ssubset_iff_exists.mp lt
      obtain ⟨z,rfl⟩ := b.view_onto (q.unique_injective D) live t
      exact ⟨_,(mem _).mpr ⟨z,ht,rfl⟩,fun old => out ((q.unique_solution D z.values fun v => (z v).property).mpr old)⟩
    · intro t ht
      choose ys rows eqn using fun j => (mem _).mp (ht j)
      let z (v) := u v (fun j => ys j v)
      exact (mem _).mpr ⟨z,cl () (fun j => b.view (ys j)) rows,funext fun i =>
        (congrArg (w _) (funext (fun j => congrFun (eqn j) i))).trans (law _ _).symm⟩
  obtain ⟨y,hy,e⟩ := (mem _).mp (h U strict)
  exact (eqView e).symm ▸ hy

theorem raw_to_core {w : V → Op A m} {u : ∀ v, Op (DomainAt D v) m}
    (law : ∀ v x, (u v x).val = w v (fun j => (x j).val))
    (live : ∀ v, ∃ a, (v,a) ∈ D) (x : DomainAssignment D) (h : q.hitsRaw D w x) :
    ((q.coreTable D).cover u).Satisfied x.values := by
  let b := q.uniqueTable D
  apply ((q.coreTable D).mem_onScope _ ((q.coreTable D).view x)).mpr
  exact b.essential_preserves_cover (q.unique_injective D) live ((b.mem_onScope _ (b.view x)).mp (q.raw_to_unique D law live x h))

end ZhukCSP.Table
