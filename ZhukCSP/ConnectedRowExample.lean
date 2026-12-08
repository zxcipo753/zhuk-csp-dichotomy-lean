import ZhukCSP.ConnectedIncidencePaths
import ZhukCSP.BooleanIncidenceLabel
import ZhukCSP.ComponentReduction

namespace ZhukCSP.Simplified.BooleanIncidence

abbrev V := Fin 4
def side (i : V) := decide (i.val < 2)
def mate : V → V := ![1,0,3,2]
def across : V → V := ![2,2,0,0]

theorem mate_laws : ∀ i : V, mate i ≠ i ∧ side (mate i) = side i ∧ side (across i) ≠ side i := by decide

/-- The product of two equality relations, presented as one constraint
on four different variables. Every coordinate is essential. -/
def row : Table V Bool := ⟨4,id,Finset.univ.filter (fun t => ∀ i j, side i = side j → t i = t j)⟩
def net (_ : Unit) := row
def dom : Domains V Bool := Finset.univ
def bit (v : V) : DomainAt dom v ≃ Bool := ⟨Subtype.val,fun b => ⟨b,Finset.mem_univ _⟩,
  fun _ => rfl,fun _ => rfl⟩
def op (v : V) (x : Fin 5 → DomainAt dom v) := (bit v).symm (w (bit v ∘ x))
theorem op_hom (v : V) : AlgHom (singleAlg (op v)) (singleAlg w) (bit v) := fun _ _ => rfl

theorem op_special (v : V) : SpecialWNU (op v) := by
  have hom : AlgHom (singleAlg w) (singleAlg (op v)) (bit v).symm := fun _ _ => rfl
  exact special_wnu_image special hom (bit v).symm.surjective

theorem row_iff (t : V → Bool) : t ∈ row.rows ↔ ∀ i j, side i = side j → t i = t j :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

theorem compatible : row.CompatibleOn dom op := by
  intro x h
  exact (row_iff _).mpr (fun i j same => congrArg w (funext (fun k => (row_iff _).mp (h k) i j same)))

theorem subdirect : SolutionsSubdirect net dom := by
  intro v a _
  exact ⟨fun _ => a,⟨fun _ => Finset.mem_univ _,fun _ => (row_iff _).mpr (fun _ _ _ => rfl)⟩,rfl⟩

theorem linked : InstanceLinked net dom := by
  intro v _ a b ha _
  let k := across v
  let t (i : V) := if side i = side v then b else a
  have valid : row.Valid dom t := ⟨(row_iff _).mpr (fun i j e => by simp [t,e]),
    fun _ => Finset.mem_univ _,fun _ _ e => congrArg t e⟩
  let first := Walk.step (net := net) () v k (.nil v)
  have start : first.Connects dom a a := ⟨fun _ => a,⟨(row_iff _).mpr (fun _ _ _ => rfl),
    fun _ => Finset.mem_univ _,fun _ _ _ => rfl⟩,⟨rfl,ha⟩,rfl⟩
  exact ⟨Walk.step (net := net) () k v first,t,valid,(show t k = a from ite_eq_right (mate_laws v).2.2).symm ▸ start,ite_eq_left rfl⟩

theorem fill_here (q : Table E A) {D : Domains E A} (i : Fin q.arity)
    (a : DomainAt D (q.scope i)) (t : q.Tail D i) : (q.fill i a t i).val = a.val := by
  simp [Table.fill]

theorem fill_other (q : Table E A) {D : Domains E A} (i j : Fin q.arity) (ne : j ≠ i)
    (a : DomainAt D (q.scope i)) (t : q.Tail D i) : (q.fill i a t j).val = (t ⟨j,ne⟩).val := by
  simp [Table.fill,ne]

theorem shared_iff (i : V) (a b : DomainAt dom i) : Shared (row.splitRow dom i) a b ↔ a = b := by
  constructor
  · rintro ⟨t,ha,hb⟩
    have law (z : DomainAt dom i) (hz : row.splitRow dom i z t) :
        z.val = (t ⟨mate i,(mate_laws i).1⟩).val := by
      have rel := (row_iff _).mp hz i (mate i) (mate_laws i).2.1.symm
      exact (fill_here row i z t).symm.trans (rel.trans (fill_other row i (mate i) (mate_laws i).1 z t))
    exact Subtype.ext ((law a ha).trans (law b hb).symm)
  · rintro rfl
    obtain ⟨t,h⟩ := splitRow_left_total (net := net) (subdirect_cycle_consistent subdirect).1 () i a
    exact ⟨t,h,h⟩

def incidences : RectangularIncidences net dom op where
  con _ v := eqCon.pull (op_hom v)
  shared _ i a b := (Subtype.ext_iff.symm.trans (shared_iff i a b).symm)
  rect _ i _ _ _ _ h₁ h₂ h₃ := ((shared_iff i _ _).mp ⟨_,h₁,h₂⟩).symm ▸ h₃

theorem connected : ConnectedIncidences incidences :=
  ⟨fun _ v _ => (irreducible_pull_iff (op_hom v) (bit v).surjective eqCon).mpr equality_irreducible,
    fun _ _ => Relation.ReflTransGen.refl⟩

theorem absent_labels (i : V) (p : Nat) : ¬ Nonempty (PrimeBridgeLabel (incidences.con () i) p) := by
  rintro ⟨L⟩
  exact no_prime_label p (label_of_equiv (bit i) (op_hom i) L)

/-- The hypotheses in the printed statement of Lemma 34(p) hold on this
network. Even irreducibility of the instance and subdirect solutions hold.
The product row lacks the corner between coordinates in different pairs. -/
theorem connected_linked_without_label :
    (∀ v, SpecialWNU (op v)) ∧ row.CompatibleOn dom op ∧ CycleConsistent net dom ∧
    Irreducible net dom ∧ ConnectedIncidences incidences ∧ InstanceLinked net dom ∧
    ∀ i p, ¬ Nonempty (PrimeBridgeLabel (incidences.con () i) p) :=
  ⟨op_special,compatible,subdirect_cycle_consistent subdirect,subdirect_irreducible subdirect,
    connected,linked,absent_labels⟩

end ZhukCSP.Simplified.BooleanIncidence
