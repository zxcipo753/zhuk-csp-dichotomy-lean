import ZhukCSP.CrucialConstraints
import ZhukCSP.CoverProjection

namespace ZhukCSP

/-- Meet of the strict compatible weakenings of one relation on its scope. -/
def relationCover (M : Alg S X) (R : Set X) : Set X :=
  {x | ∀ Q, IsSubuniverse M Q → R ⊂ Q → x ∈ Q}

theorem relationCover_closed (M : Alg S X) (R : Set X) : IsSubuniverse M (relationCover M R) :=
  fun s x h Q cl lt => cl s x (fun i => h i Q cl lt)

theorem subset_relationCover (M : Alg S X) (R : Set X) : R ⊆ relationCover M R :=
  fun _ h _ _ lt => lt.le h

/-- A critical missing tuple makes the meet of all strict weakenings
the unique least strict compatible enlargement of the relation. -/
theorem critical_relation_cover {M : Alg S X} {R : Set X} (missing : ∃ x ∈ relationCover M R, x ∉ R) :
    IsLeast {Q | IsSubuniverse M Q ∧ R ⊂ Q} (relationCover M R) := by
  obtain ⟨x,all,miss⟩ := missing
  exact ⟨⟨relationCover_closed M R,lt_of_le_of_ne (subset_relationCover M R) (fun e => miss (e.symm ▸ all))⟩,
    fun Q h _ hcover => hcover Q h.1 h.2⟩

abbrev Table.Local (q : Table V A) (D : Domains V A) :=
  (i : Fin q.arity) → DomainAt D (q.scope i)

def Table.typedRows (q : Table V A) (D : Domains V A) : Set (q.Local D) :=
  {x | (fun i => (x i).val) ∈ q.rows}

def Table.view (q : Table V A) {D : Domains V A} (x : DomainAssignment D) : q.Local D :=
  fun i => x (q.scope i)

theorem Table.view_onto (q : Table V A) {D : Domains V A} (inj : Function.Injective q.scope)
    (inh : ∀ v, ∃ a, (v,a) ∈ D) : Function.Surjective (q.view (D := D)) := by
  classical
  intro y
  let s (v : V) : DomainAt D v := if h : ∃ i, q.scope i = v then ⟨(y h.choose).val,
    (congrArg (fun v => (v,(y h.choose).val) ∈ D) h.choose_spec).mp (y h.choose).property⟩
    else ⟨_,(inh v).choose_spec⟩
  refine ⟨s,funext (fun i => ?_)⟩
  have h : ∃ j, q.scope j = q.scope i := ⟨i,rfl⟩
  change s (q.scope i) = y i
  dsimp only [s]; rw [dite_eq_left h]
  exact Subtype.ext (congrArg (fun j => (y j).val) (inj h.choose_spec))

/-- Materialize a typed compatible relation as a table on the same scope. -/
noncomputable def Table.onScope [Fintype A] (q : Table V A) {D : Domains V A} (R : Set (q.Local D)) :
    Table V A := by
  classical exact ⟨q.arity,q.scope,Finset.univ.filter (fun z => ∃ y ∈ R, ∀ i, (y i).val = z i)⟩

theorem Table.mem_onScope [Fintype A] (q : Table V A) {D : Domains V A} (R : Set (q.Local D))
    (y : q.Local D) : (fun i => (y i).val) ∈ (q.onScope R).rows ↔ y ∈ R := by
  classical
  change _ ∈ Finset.filter _ Finset.univ ↔ _
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨z,h,e⟩ => (funext (fun i => Subtype.ext (e i)) : z=y) ▸ h,fun h => ⟨y,h,fun _ => rfl⟩⟩

theorem Table.valid_onScope [Fintype A] (q : Table V A) {D : Domains V A} {R : Set (q.Local D)}
    (le : q.typedRows D ⊆ R) {z} (h : q.Valid D z) : (q.onScope R).Valid D z :=
  ⟨(q.mem_onScope R (fun i => ⟨z i,h.2.1 i⟩)).mpr (le h.1),h.2⟩

theorem Table.compatible_onScope [Fintype A] (q : Table V A) {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} {R : Set (q.Local D)}
    (cl : IsSubuniverse (singleAlg (piOp fun i => w (q.scope i))) R) : (q.onScope R).CompatibleOn D w :=
  fun x h => (q.mem_onScope R _).mpr (cl () x (fun k => (q.mem_onScope R _).mp (h k)))

noncomputable def Table.cover [Fintype A] (q : Table V A) {D : Domains V A}
    (w : ∀ v, Op (DomainAt D v) m) : Table V A :=
  q.onScope (relationCover (singleAlg (piOp fun i => w (q.scope i))) (q.typedRows D))

theorem Table.valid_cover [Fintype A] (q : Table V A) {D : Domains V A}
    (w : ∀ v, Op (DomainAt D v) m) {z} (h : q.Valid D z) : (q.cover w).Valid D z :=
  q.valid_onScope (subset_relationCover _ _) h

end ZhukCSP
