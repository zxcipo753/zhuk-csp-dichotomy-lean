import ZhukCSP.StrongParentDivisors
import ZhukCSP.FirstDisjointSteps

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B : Subalg X}

/-- Descent by Lemma 13 reaches a singleton from every rooted parent. -/
theorem strong_singleton_below (br : Strong B (Subalg.full X)) :
    ∃ (E : Subalg X) (e : X), Strong E B ∧ E.elts = {e} := by
  classical
  let good (U : Set X) := ∃ C : Subalg X, C.elts = U ∧ Strong C B
  obtain ⟨_,_,minU⟩ := exists_minimal_subset (P := good) (U := B.elts) ⟨B,rfl,.refl B⟩
  obtain ⟨C,rfl,path⟩ := minU.1
  have small : Subsingleton C.alg := by
    rcases subsingleton_or_nontrivial C.alg with h | h
    · exact h
    · let _ : Nontrivial C.alg := h
      obtain ⟨U,edge⟩ := next_at_strong_parent (path.trans br)
      obtain ⟨T,σ,st⟩ : ∃ T σ, StepAt T σ U C := by
        rcases edge with e | e | e | e <;> exact ⟨_,e.choose,e.choose_spec⟩
      exact (st.1.not_ge (minU.2 ⟨U,rfl,.cons ⟨σ,st⟩ path⟩ st.1.subset)).elim
  obtain ⟨e,ce⟩ := C.live
  exact ⟨C,e,path,Set.ext fun x => ⟨fun hx => congrArg Subtype.val (small.elim (⟨x,hx⟩ : C.alg) ⟨e,ce⟩),
    fun (h : x=e) => h ▸ ce⟩⟩

/-- A common quotient label of two rooted parents can be chosen as a
globally strong singleton. Both witnesses remain in their respective parents. -/
theorem strong_common_anchor {P : Subalg X} (br : Strong B (Subalg.full X)) (pr : Strong P (Subalg.full X))
    (hit : (B.elts ∩ P.elts).Nonempty) :
    ∃ (E : Subalg X) (e : X), Strong E (Subalg.full X) ∧ E.elts = {e} ∧ e ∈ B.elts ∧ e ∈ P.elts := by
  let root := strong_meet_root br pr hit
  obtain ⟨E,e,path,eqn⟩ := strong_singleton_below root
  have he : e ∈ E.elts := eqn.symm ▸ Set.mem_singleton e
  exact ⟨E,e,path.trans root,eqn,path.subset he⟩

end ZhukCSP.Simplified
