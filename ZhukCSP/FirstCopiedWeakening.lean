import ZhukCSP.CopiedComponentFormula

namespace ZhukCSP

variable {V A J : Type} [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    {H : RectangularIncidences net D w} {Ω : Set J}
    {irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)}

omit [Fintype V] in
/-- If the newly covered row happened to hold exactly, the same witnesses
would satisfy the formula before the change. -/
theorem CopiedComponentFormula.restoreRow {W : Set Ω} {r : Ω}
    (z : CopiedComponentFormula H Ω irr E (insert r W)) (exactRow : (net r.val).Satisfied z.copied.values) :
    Nonempty (CopiedComponentFormula H Ω irr E W) := by
  classical
  refine ⟨{z with copiedRows := ?_, shadowRows := fun k hk => z.shadowRows k (Set.mem_insert_of_mem _ hk)}⟩
  intro k off
  by_cases same : k = r
  · exact same ▸ exactRow
  · exact z.copiedRows k (fun h => (Set.mem_insert_iff.mp h).elim same off)

/-- In the crossing construction, if T3 has a reduced solution then
weakening a single copied row first creates one. The new row has a marked
occurrence and every witness for the feasible formula violates that row. -/
theorem first_copied_weakening [Fintype J] (le : E ⊆ D) (bad : ¬ ∃ t, NetworkSolution net E t) {s}
    (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s) :
    ∃ (W : Finset Ω) (r : Ω), (↑W : Set Ω) ⊆ markedCopyRows H Ω ∧ r ∉ W ∧ r ∈ markedCopyRows H Ω ∧
      ¬ Nonempty (CopiedComponentFormula H Ω irr E (↑W : Set Ω)) ∧
      Nonempty (CopiedComponentFormula H Ω irr E (insert r (↑W : Set Ω))) ∧
      ∀ z : CopiedComponentFormula H Ω irr E (insert r (↑W : Set Ω)), ¬ (net r.val).Satisfied z.copied.values := by
  classical
  let marked := (markedCopyRows H Ω).toFinset
  let P (F : Finset Ω) := Nonempty (CopiedComponentFormula H Ω irr E (↑F : Set Ω))
  have base : ¬ P ∅ := by
    intro hz
    have e : (↑(∅ : Finset Ω) : Set Ω) = ∅ := Finset.coe_empty
    obtain ⟨z⟩ := (congrArg (fun W => Nonempty (CopiedComponentFormula H Ω irr E W)) e).mp hz
    exact bad ⟨_,z.restore H Ω irr⟩
  have full : P marked := by simpa [P,marked] using copiedComponent_of_t3 H Ω irr le h
  have edge (F : Finset Ω) : P F → ∃ (W : Finset Ω) (r : Ω),
      W ⊆ F ∧ r ∈ F ∧ r ∉ W ∧ ¬ P W ∧ P (insert r W) := by
    induction F using Finset.induction_on with
    | empty => intro feasible; exact (base feasible).elim
    | insert r F fresh ih =>
      intro feasible
      by_cases prev : P F
      · obtain ⟨W,k,sub,hk,off,no,yes⟩ := ih prev
        exact ⟨W,k,sub.trans (Finset.subset_insert ..),Finset.mem_insert_of_mem hk,off,no,yes⟩
      · exact ⟨F,r,Finset.subset_insert ..,Finset.mem_insert_self ..,fresh,prev,feasible⟩
  obtain ⟨W,r,sub,mem,off,no,yes⟩ := edge marked full
  have next : Nonempty (CopiedComponentFormula H Ω irr E (insert r (↑W : Set Ω))) := by
    simpa only [P,Finset.coe_insert] using yes
  exact ⟨W,r,fun _ hk => Set.mem_toFinset.mp (sub hk),off,Set.mem_toFinset.mp mem,no,next,
    fun z eqn => no (z.restoreRow eqn)⟩

end ZhukCSP
