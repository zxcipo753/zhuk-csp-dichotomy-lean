import ZhukCSP.CrucialSeparation
import ZhukCSP.SubconstraintCopies

namespace ZhukCSP

/-- The key-subconstraint part of 9.5 on actual tables. Each formula uses
literal copies of the subnetwork. Distinct formulas can share their exposed
variables, with every other variable indexed by the formula and row. -/
theorem separating_key_subnetworks [Finite I] [Finite H] [Finite A]
    (net : J → Table (I ⊕ H) A) (D : Domains (I ⊕ H) A)
    (E : Set ((i : I) → DomainAt D (.inl i))) (sd : CoordinateSubdirect (boundaryRelation net D))
    (outside : E.Nonempty) (bad : Disjoint E (boundaryRelation net D)) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (form : K → CopyFormula I),
      let Q := fun k => (form k).defines (boundaryRelation net D)
      (¬ ∃ x ∈ E, ∀ k, x ∈ Q k) ∧
      ∀ k, CoordinateSubdirect (Q k) ∧
        (∀ x, x ∈ Q k ↔ ∃ s, NetworkSolution ((form k).network net) ((form k).domains D) s ∧
          ∀ i, s (.inl ⟨i,none⟩) = (x i).val) ∧
        ∃ a ∈ E, KeyTuple (Q k) a ∧ (∀ l, l ≠ k → a ∈ Q l) ∧
          ∀ cut, ¬ cornerExtension cut (Q k) ⊆ Q k → a ∈ cornerExtension cut (Q k) := by
  classical
  obtain ⟨L,ne,none,rows⟩ := exists_key_copy_separators sd outside bad
  choose form hf using fun k : L => (rows k.val k.property).1
  refine ⟨L,Fintype.ofFinite _,ne.to_subtype,form,?_,?_⟩
  · dsimp only
    rintro ⟨x,hx,all⟩
    exact none ⟨x,hx,fun Q hQ => (congrArg (x ∈ ·) (hf ⟨Q,hQ⟩)).mp (all ⟨Q,hQ⟩)⟩
  · dsimp only
    intro k
    obtain ⟨rep,sub,a,ha,key,others,bigger⟩ := rows k.val k.property
    refine ⟨(hf k).symm ▸ sub,(form k).defines_network net D,a,ha,(hf k).symm ▸ key,?_,?_⟩
    · intro l neq; exact (hf l).symm ▸ others _ l.property (fun eqn => neq (Subtype.ext eqn))
    · rw [hf k]; exact separating_tuple_in_threeCopy rep bigger

end ZhukCSP
