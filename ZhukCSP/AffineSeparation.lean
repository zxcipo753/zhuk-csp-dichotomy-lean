import ZhukCSP.AffineCornerCompletion
import ZhukCSP.SeparatingNetworks

namespace ZhukCSP

/-- The 9.5 separators have the full parallelogram property on a boundary
whose prime quotients separate points. Each separator is represented by its
own finite network of actual copies. -/
theorem separating_rectangular_subnetworks [Finite I] [Finite H] [Finite A]
    {net : J → Table (I ⊕ H) A} {D : Domains (I ⊕ H) A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (cl : ∀ r, (net r).CompatibleOn D w) (idem : ∀ i, Idempotent (w (.inl i)))
    (sep : ∀ i a b, (primeKernel (w (.inl i))).r a b → a = b)
    (E : Set ((i : I) → DomainAt D (.inl i))) (sd : CoordinateSubdirect (boundaryRelation net D))
    (outside : E.Nonempty) (bad : Disjoint E (boundaryRelation net D)) :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (form : K → CopyFormula I),
      let Q := fun k => (form k).defines (boundaryRelation net D)
      (¬ ∃ x ∈ E, ∀ k, x ∈ Q k) ∧ ∀ k, CoordinateSubdirect (Q k) ∧
        (∀ cut, cornerExtension cut (Q k) = Q k) ∧
        (∀ x, x ∈ Q k ↔ ∃ s, NetworkSolution ((form k).network net) ((form k).domains D) s ∧
          ∀ i, s (.inl ⟨i,none⟩) = (x i).val) ∧
        ∃ a ∈ E, KeyTuple (Q k) a ∧ ∀ l, l ≠ k → a ∈ Q l := by
  obtain ⟨K,fin,ne,form,no,each⟩ := separating_key_subnetworks net D E sd outside bad
  refine ⟨K,fin,ne,form,no,?_⟩
  dsimp only
  intro k
  obtain ⟨direct,real,a,ha,key,others,_⟩ := each k
  exact ⟨direct,copy_subnetwork_rectangular_of_linear_boundary cl idem sep (form k),real,a,ha,key,others⟩

/-- The three literal copies in 9.9 have exactly the original feasible
boundary assignments under prime-kernel separation. The outside formula
may impose any condition on the shared boundary values. -/
theorem threeCopy_network_extension_iff [Finite I] [Finite H] [Finite A]
    {net : J → Table (I ⊕ H) A} {D : Domains (I ⊕ H) A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (cl : ∀ r, (net r).CompatibleOn D w) (idem : ∀ i, Idempotent (w (.inl i)))
    (sep : ∀ i a b, (primeKernel (w (.inl i))).r a b → a = b) (cut : Set I)
    (E : Set ((i : I) → DomainAt D (.inl i))) :
    (∃ x ∈ E, ∃ s, NetworkSolution ((cornerFormula cut).network net) ((cornerFormula cut).domains D) s ∧
      ∀ i, s (.inl ⟨i,none⟩) = (x i).val) ↔
     ∃ x ∈ E, ∃ s, NetworkSolution net D s ∧ ∀ i, s (.inl i) = (x i).val := by
  have eqn := copy_subnetwork_rectangular_of_linear_boundary cl idem sep (CopyFormula.atom I) cut
  rw [CopyFormula.defines_atom] at eqn
  have atX (x) := (cornerFormula cut).defines_network net D x
  simp_rw [← atX,cornerFormula_defines,eqn,boundaryRelation_iff]

/-- An exterior condition that factors through the prime quotients gives
the 9.9 equisatisfiability conclusion even when individual boundary points
are indistinguishable in every prime quotient. -/
theorem threeCopy_network_extension_of_saturated_exterior [Finite I] [Finite H] [Finite A]
    {net : J → Table (I ⊕ H) A} {D : Domains (I ⊕ H) A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (cl : ∀ r, (net r).CompatibleOn D w) (idem : ∀ i, Idempotent (w (.inl i)))
    (cut : Set I) (E : Set ((i : I) → DomainAt D (.inl i)))
    (sat : ∀ x ∈ E, ∀ y, (∀ i, (primeKernel (w (.inl i))).r (y i) (x i)) → y ∈ E) :
    (∃ x ∈ E, ∃ s, NetworkSolution ((cornerFormula cut).network net) ((cornerFormula cut).domains D) s ∧
      ∀ i, s (.inl ⟨i,none⟩) = (x i).val) ↔
     ∃ x ∈ E, ∃ s, NetworkSolution net D s ∧ ∀ i, s (.inl i) = (x i).val := by
  have atX (x) := (cornerFormula cut).defines_network net D x
  simp_rw [← atX,cornerFormula_defines,← boundaryRelation_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,hy,e⟩ := cornerExtension_lifts_primeKernel idem (boundaryRelation_closed cl) h
    exact ⟨y,sat x hx y e,hy⟩
  · exact fun ⟨x,hx,h⟩ => ⟨x,hx,cornerExtension_contains cut _ h⟩

end ZhukCSP
