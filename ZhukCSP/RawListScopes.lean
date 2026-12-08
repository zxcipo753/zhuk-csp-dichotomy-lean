import ZhukCSP.CoherentListWeakenings
import ZhukCSP.SearchCuts

namespace ZhukCSP.Simplified

open Search

variable {qs : Input n d} {D : State n d} {w : Fin n → Op (Fin d) m}
    {alts : Table (Fin n) (Fin d) → Input n d}

/-- Assignments satisfying an enumerated list of strict supersets meet
every strict coherent enlargement, in any enumeration order. -/
theorem hits_of_alternatives (q : Table (Fin n) (Fin d)) (x : DomainAssignment D)
    (enum : ∀ U, q.RawStrict D w U → Table.mk q.arity q.scope U ∈ alts q)
    (h : ∀ t ∈ alts q, t.Satisfied x.values) : q.hitsRaw D w x :=
  fun U strict => h _ (enum U strict)

/-- Simultaneous weakening of the literal list. -/
theorem raw_all_of_flatMap (enum : ∀ q ∈ qs, ∀ U, q.RawStrict D w U → Table.mk q.arity q.scope U ∈ alts q)
    (sd : SolutionsSubdirect (listNetwork (qs.flatMap alts)) D) :
    ∀ v a, (v,a) ∈ D → ∃ x : DomainAssignment D, (x v).val=a ∧ ∀ r, (listNetwork qs r).hitsRaw D w x := by
  intro v a ha
  obtain ⟨s,sol,e⟩ := sd v a ha
  let x : DomainAssignment D := fun j => ⟨s j,sol.1 j⟩
  refine ⟨x,e,fun r => hits_of_alternatives _ x (enum _ (qs.get_mem r)) ?_⟩
  intro t ht
  obtain ⟨j,ej⟩ := List.mem_iff_get.mp (List.mem_flatMap.mpr ⟨_,qs.get_mem r,ht⟩)
  exact ej ▸ sol.2 j

/-- Replacing one occurrence leaves every other list index available,
including equal tables at different indices. -/
theorem raw_single_of_splice (r : Fin qs.length) (x : DomainAssignment D)
    (enum : ∀ U, (qs.get r).RawStrict D w U → Table.mk (qs.get r).arity (qs.get r).scope U ∈ alts (qs.get r))
    (h : ∀ j, (listNetwork (qs.take r.val ++ alts (qs.get r) ++ qs.drop (r.val+1)) j).Satisfied x.values) :
    (∀ s, s ≠ r → (listNetwork qs s).Satisfied x.values) ∧ (qs.get r).hitsRaw D w x := by
  have member (q) (mem : q ∈ qs.take r.val ++ alts (qs.get r) ++ qs.drop (r.val+1)) : q.Satisfied x.values := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact h j
  constructor
  · intro s ne; apply member
    by_cases lt : s.val<r.val
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_take_iff_getElem.mpr
        ⟨s.val,Nat.lt_min.mpr ⟨lt,s.isLt⟩,rfl⟩))
    · have gt : r.val < s.val := lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun e => ne (Fin.ext e.symm))
      have e : r.val+1+(s.val-(r.val+1))=s.val := by omega
      apply List.mem_append_right _ (List.mem_drop_iff_getElem.mpr ⟨s.val-(r.val+1),by have := s.isLt; omega,?_⟩)
      simp [e,List.get_eq_getElem]
  · exact hits_of_alternatives _ x enum (fun t ht => member t
      (List.mem_append_left _ (List.mem_append_right _ ht)))

end ZhukCSP.Simplified
