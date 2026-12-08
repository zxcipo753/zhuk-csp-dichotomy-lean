import ZhukCSP.ThreeCopyPartitions

namespace ZhukCSP

variable {I : Type} {A : I → Type}

def CoordinateSubdirect (R : Set ((i : I) → A i)) := ∀ i a, ∃ x ∈ R, x i = a

/-- The separating-family and key-tuple conclusions of 9.5. The external
relation consists of projections of solutions after deleting the subconstraint.
Each selected relation is represented by finite fresh copies of the original. -/
theorem exists_key_copy_separators [Finite I] [∀ i, Finite (A i)] {R E : Set ((i : I) → A i)}
    (sd : CoordinateSubdirect R) (outside : E.Nonempty) (bad : Disjoint E R) :
    ∃ L : Set (Set ((i : I) → A i)), L.Nonempty ∧ (¬ ∃ x ∈ E, ∀ Q ∈ L, x ∈ Q) ∧
      ∀ Q ∈ L, Q ∈ copyRelations R ∧ CoordinateSubdirect Q ∧
        ∃ a ∈ E, KeyTuple Q a ∧ (∀ T ∈ L, T ≠ Q → a ∈ T) ∧
          ∀ T ∈ copyRelations R, Q ⊂ T → a ∈ T := by
  classical
  have no : ¬ ∃ x ∈ E, ∀ Q ∈ copyRelations R, x ∈ Q :=
    fun ⟨x,hx,h⟩ => Set.disjoint_left.mp bad hx (h R ⟨CopyFormula.atom I,CopyFormula.defines_atom R⟩)
  obtain ⟨L,rep,ne,none,rows⟩ := exists_crucial_family (copyRelations R) E outside no
  refine ⟨L,ne,none,fun Q hQ => ?_⟩
  obtain ⟨a,ha,miss,rest,maximal⟩ := rows Q hQ
  obtain ⟨F,hF⟩ := rep hQ
  have sub : R ⊆ Q := hF ▸ F.contains R
  exact ⟨⟨F,hF⟩,fun i b => by obtain ⟨x,hx,e⟩ := sd i b; exact ⟨x,sub hx,e⟩,
    a,ha,keyTuple_of_maximal_copy ⟨F,hF⟩ miss maximal,rest,maximal⟩

/-- For a nonrectangular selected relation the same separating tuple solves
the three-copy replacement together with every other selected constraint. -/
theorem separating_tuple_in_threeCopy [Finite I] [∀ i, Finite (A i)] {R Q : Set ((i : I) → A i)}
    (rep : Q ∈ copyRelations R) {a} (all : ∀ T ∈ copyRelations R, Q ⊂ T → a ∈ T)
    (cut : Set I) (fails : ¬ cornerExtension cut Q ⊆ Q) :
    ∃ y, spliceTuple cut a y ∈ Q ∧ y ∈ Q ∧ spliceTuple cut y a ∈ Q := by
  have h := copyRelations_subst rep (cornerFormula cut)
  rw [cornerFormula_defines] at h
  exact all _ h (lt_of_le_of_ne (cornerExtension_contains cut Q) (fun e => fails e.ge))

end ZhukCSP
