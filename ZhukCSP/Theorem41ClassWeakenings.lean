import ZhukCSP.CrucialClassFamilies
import ZhukCSP.ConstraintCovers

namespace ZhukCSP.Simplified

/-- The family of weakenings in Theorem 41, Case 2, on actual table scopes.
Each selected network fails at its own class. At that class every member
row has an assignment satisfying all the other rows and all its proper
compatible weakenings. Duplicate predicates on different scopes may use
either original presentation. -/
theorem table_class_weakenings [Fintype V] [Fintype A] [Finite Q]
    (net : J → Table V A) (D : Domains V A) (w : ∀ v, Op (DomainAt D v) n)
    (cl : ∀ r, (net r).CompatibleOn D w)
    (sur : ∀ r, Function.Surjective ((net r).view (D := D)))
    (box : Q → Set (DomainAssignment D)) (classes : Set Q) (live : classes.Nonempty)
    (bad : ∀ q ∈ classes, ¬ ∃ x ∈ box q, ∀ r, (net r).view x ∈ (net r).typedRows D) :
    ∃ (I : Set (Set Q)) (rows : I → Set (Set (DomainAssignment D))), I.Nonempty ∧
      (¬ ∃ q ∈ classes, ∀ i, q ∈ classSpectrum box (rows i)) ∧
      ∀ i, ∃ q ∈ classes, q ∉ classSpectrum box (rows i) ∧
        (∀ j, j ≠ i → q ∈ classSpectrum box (rows j)) ∧ ∀ P ∈ rows i,
        ∃ (r : J) (R : Set ((net r).Local D)), (net r).typedRows D ⊆ R ∧
          IsSubuniverse (singleAlg (piOp fun j => w ((net r).scope j))) R ∧ P = (net r).view ⁻¹' R ∧
          ∃ x ∈ box q, (net r).view x ∉ R ∧ (∀ S ∈ rows i, S ≠ P → x ∈ S) ∧
            (net r).view x ∈ relationCover (singleAlg (piOp fun j => w ((net r).scope j))) R := by
  let allowed : Set (Set (DomainAssignment D)) := {P | ∃ (r : J) (R : Set ((net r).Local D)),
    (net r).typedRows D ⊆ R ∧ IsSubuniverse (singleAlg (piOp fun j => w ((net r).scope j))) R ∧ P = (net r).view ⁻¹' R}
  have excluded (q) (qc : q ∈ classes) : q ∉ classSpectrum box allowed := by
    rintro ⟨x,bx,h⟩
    exact bad q qc ⟨x,bx,fun r => h _ ⟨r,(net r).typedRows D,Set.Subset.rfl,fun _ => cl r,rfl⟩⟩
  obtain ⟨I,rows,ne,allowedRows,absent,priv⟩ := crucial_class_family allowed box classes live excluded
  refine ⟨I,rows,ne,absent,fun i => ?_⟩
  obtain ⟨q,qc,out,others,each⟩ := priv i
  refine ⟨q,qc,out,others,fun P hp => ?_⟩
  obtain ⟨r,R,sub,closed,eqn⟩ := allowedRows i hp
  obtain ⟨x,bx,miss,rest,larger⟩ := each P hp
  refine ⟨r,R,sub,closed,eqn,x,bx,fun h => miss ((Set.ext_iff.mp eqn x).mpr h),rest,fun S sc ss => ?_⟩
  apply larger ((net r).view ⁻¹' S) ⟨r,S,sub.trans ss.le,sc,rfl⟩
  rw [eqn]
  exact lt_of_le_of_ne (Set.preimage_mono ss.le) (fun e => ss.ne (Set.preimage_injective.mpr (sur r) e))

end ZhukCSP.Simplified

