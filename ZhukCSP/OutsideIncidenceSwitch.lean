import ZhukCSP.RectangularKeyFamily
import ZhukCSP.KeyAnchorRepairs

namespace ZhukCSP

/-- Along the coordinatewise replacement of a forbidden tuple by an
allowed one, a single changed coordinate first enters the relation. -/
theorem first_coordinate_switch {I : Type} [Fintype I] {A : I → Type} {Q : Set ((i : I) → A i)}
    {x y : (i : I) → A i} (bad : x ∉ Q) (good : y ∈ Q) (M : Set I)
    (outside : ∀ i ∉ M, x i = y i) :
    ∃ j ∈ M, ∃ z z', z ∉ Q ∧ z' ∈ Q ∧ z j = x j ∧ z' j = y j ∧ ∀ i, i ≠ j → z i = z' i := by
  classical
  let mix (F : Finset I) (i : I) := if i ∈ F then y i else x i
  have edge (F : Finset I) : mix F ∈ Q → ∃ j ∈ F, ∃ z z', z ∉ Q ∧ z' ∈ Q ∧ z j = x j ∧
      z' j = y j ∧ ∀ i, i ≠ j → z i = z' i := by
    induction F using Finset.induction_on with
    | empty => intro h; exact (bad (by simpa [mix] using h)).elim
    | insert j F off ih =>
      intro h
      by_cases before : mix F ∈ Q
      · obtain ⟨i,hi,hit⟩ := ih before
        exact ⟨i,Finset.mem_insert_of_mem hi,hit⟩
      · exact ⟨j,Finset.mem_insert_self ..,mix F,mix (insert j F),before,h,by simp [mix,off],
          by simp [mix],fun i ne => by simp [mix,ne]⟩
  have last : mix M.toFinset = y := by
    funext i
    by_cases h : i ∈ M <;> simp [mix,h,outside]
  obtain ⟨j,hj,rest⟩ := edge M.toFinset (last.symm ▸ good)
  exact ⟨j,Set.mem_toFinset.mp hj,rest⟩

/-- The actual 9.5 family supplies one covered subnetwork with both
one-coordinate defects required by 8.23 in Case 2 of 9.13. The missing
diagonal tuple satisfies the exterior. The off-diagonal row and the
simultaneously restored row both extend in the original subnetwork. -/
theorem RectangularKeyFamily.outside_switch [Fintype B]
    {N : J → Table B A} {U : L → Table (B ⊕ H) A} {D : Domains (B ⊕ H) A}
    (family : RectangularKeyFamily N U D) {x offdiag corrected : (i : B) → DomainAt D (.inl i)}
    (outer : ∀ j, (N j).Satisfied (fun i => (x i).val)) (hit : offdiag ∈ boundaryRelation U D)
    (reset : corrected ∈ boundaryRelation U D) (u : B) (M : Set B) (away : u ∉ M)
    (fixU : ∀ i, i ≠ u → offdiag i = x i) (fixM : ∀ i ∉ M, x i = corrected i) :
    ∃ (F : CopyFormula B) (β : (i : B) → DomainAt D (.inl i)),
      let Q := F.defines (boundaryRelation U D)
      KeyTuple Q β ∧ CoordinateSubdirect Q ∧ (∀ cut, cornerExtension cut Q = Q) ∧
      x ∉ Q ∧ offdiag ∈ Q ∧ (∀ i, i ≠ u → offdiag i = x i) ∧
      ∃ j ∈ M, j ≠ u ∧ ∃ z z', z ∉ Q ∧ z' ∈ Q ∧ z j = x j ∧ z' j = corrected j ∧ ∀ i, i ≠ j → z i = z' i := by
  classical
  obtain ⟨K,_,_,F,none,each⟩ := family
  obtain ⟨k,miss⟩ := Classical.not_forall.mp (fun h => none ⟨x,outer,h⟩)
  obtain ⟨sd,⟨β,_,key,_⟩,rect⟩ := each k
  obtain ⟨j,hj,sw⟩ := first_coordinate_switch miss ((F k).contains _ reset) M fixM
  exact ⟨F k,β,key,sd,rect,miss,(F k).contains _ hit,fixU,j,hj,fun e => away (e ▸ hj),sw⟩

end ZhukCSP
