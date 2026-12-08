import ZhukCSP.Theorem41ClassWeakenings
import ZhukCSP.ScopedCrucialSelection
import ZhukCSP.EssentialCrucialRows

namespace ZhukCSP.Simplified

variable {V A J Q : Type} [Fintype V] [Fintype A] [Finite Q] {D : Domains V A}
    {N : J → Table V A} {w : ∀ v, Op (DomainAt D v) n}

/-- Simultaneous class selection with a literal weakening on each original
scope. The private class of each member supports all its individual row
weakenings and every other member of the family. -/
theorem scoped_class_family (distinct : ∀ r, Function.Injective (N r).scope)
    (alive : ∀ v, ∃ a, (v,a) ∈ D) (cl : ∀ r, (N r).CompatibleOn D w)
    (box : Q → Set (DomainAssignment D)) (classes : Set Q) (hit : classes.Nonempty)
    (absent : ∀ q ∈ classes, ¬ ∃ x ∈ box q, x ∈ tableSolutions N D) :
    ∃ (I : Set (Set Q)) (F : I → ScopedSelection N D w), I.Nonempty ∧
      (¬ ∃ q ∈ classes, ∀ i, ∃ x ∈ box q, x ∈ tableSolutions (F i).table D) ∧
      ∀ i, ∃ q ∈ classes, CrucialRows (F i).table D w (box q) ∧
        ∀ j, j ≠ i → ∃ x ∈ box q, x ∈ tableSolutions (F j).table D := by
  classical
  obtain ⟨I,L,ne,empty,priv⟩ := table_class_weakenings N D w cl
    (fun r => (N r).view_onto (distinct r) alive) box classes hit absent
  choose tag good miss others entries using priv
  choose r U le closed eqn witness using fun (i : I) (k : L i) => entries i k.val k.property
  let F (i : I) : ScopedSelection N D w := ⟨L i,inferInstance,r i,U i,le i,closed i⟩
  have row (i : I) (k : L i) (x : DomainAssignment D) :
      ((F i).table k).Satisfied x.values ↔ x ∈ k.val := by
    rw [eqn i k]; exact (N _).mem_onScope _ _
  have spec (i : I) (q) : (∃ x ∈ box q, x ∈ tableSolutions (F i).table D) ↔ q ∈ classSpectrum box (L i) := by
    constructor
    · rintro ⟨x,bx,sol⟩
      exact ⟨x,bx,fun P hp => (row i ⟨P,hp⟩ x).mp (sol _)⟩
    · rintro ⟨x,bx,sol⟩
      exact ⟨x,bx,fun k => (row i k x).mpr (sol k.val k.property)⟩
  refine ⟨I,F,ne,fun ⟨q,hq,s⟩ => empty ⟨q,hq,fun i => (spec i q).mp (s i)⟩,fun i =>
    ⟨tag i,good i,⟨fun s => miss i ((spec i _).mp s),?_⟩,fun j h => (spec j _).mpr (others i j h)⟩⟩
  intro k
  obtain ⟨x,bx,_,rest,weak⟩ := witness i k
  refine ⟨x,bx,fun j ne => (row i j x).mpr (rest _ j.property (fun e => ne (Subtype.ext e))),?_⟩
  have typed : ((F i).table k).typedRows D = U i k := Set.ext (fun t => (N _).mem_onScope _ t)
  exact (((F i).table k).mem_onScope _ (((F i).table k).view x)).mpr (typed.symm ▸ weak)

omit [Fintype V] [Finite Q] in
/-- Within the other members' spectra, a class is private for this member
exactly when each of its one-row replacements has a witness there. -/
theorem crucial_at_common_weakenings {I : Type} (F : I → ScopedSelection N D w)
    (box : Q → Set (DomainAssignment D)) {q : Q} (i : I)
    (absent : ¬ ∀ j, ∃ x ∈ box q, x ∈ tableSolutions (F j).table D)
    (others : ∀ j, j ≠ i → ∃ x ∈ box q, x ∈ tableSolutions (F j).table D)
    (weak : ∀ r, ∃ x ∈ box q, (∀ k, k ≠ r → ((F i).table k).Satisfied x.values) ∧
      (((F i).table r).cover w).Satisfied x.values) :
    CrucialRows (F i).table D w (box q) :=
  ⟨fun h => absent (fun j => (Classical.em (j=i)).elim (fun e => e ▸ h) (others j)),weak⟩

end ZhukCSP.Simplified
