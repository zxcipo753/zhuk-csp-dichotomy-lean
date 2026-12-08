import ZhukCSP.CenterEssential
import ZhukCSP.NetworkLifting

namespace ZhukCSP

/-- For a common ternary absorption term, feasibility of all two-coordinate
pins suffices for simultaneous feasibility. This is the finite intersection
step needed for center restrictions in the tree argument of 9.2. -/
theorem ternary_box_of_pairs {I : Type} [Fintype I] {B : I → Type} {M : Alg S X}
    {N : ∀ i, Alg S (B i)} {f : ∀ i, X → B i} (hf : ∀ i, AlgHom M (N i) (f i))
    (t : Term S (Fin 3)) {U : ∀ i, Set (B i)} (abs : ∀ i, AbsorbsWith (N i) t (U i) Set.univ)
    {R : Set X} (cl : IsSubuniverse M R) (ne : R.Nonempty)
    (pairs : ∀ i j, ∃ x ∈ R, f i x ∈ U i ∧ f j x ∈ U j) :
    ∃ x ∈ R, ∀ i, f i x ∈ U i := by
  classical
  have build (F : Finset I) : ∃ x ∈ R, ∀ i ∈ F, f i x ∈ U i := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      by_cases large : 2 < F.card
      · obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := Finset.two_lt_card_iff.mp large
        let coord : Fin 3 → I := ![a,b,c]
        have inside (i : Fin 3) : coord i ∈ F := by fin_cases i <;> assumption
        have inj : Function.Injective coord := by
          intro i j e; fin_cases i <;> fin_cases j <;> simp_all [coord]
        choose x hx good using fun j => ih (F.erase (coord j)) (Finset.erase_ssubset (inside j))
        refine ⟨t.eval M x,term_closed cl t x hx,fun i hi => ?_⟩
        rw [hom_term (hf i)]
        have exception : ∃ j : Fin 3, ∀ l ≠ j, i ≠ coord l := by
          by_cases h : ∃ j, coord j = i
          · obtain ⟨j,rfl⟩ := h; exact ⟨j,fun l ne e => ne (inj e.symm)⟩
          · exact ⟨0,fun l _ e => h ⟨l,e.symm⟩⟩
        obtain ⟨j,hj⟩ := exception
        exact abs i _ j (fun _ => trivial) (fun l e => good l i (Finset.mem_erase.mpr ⟨hj l e,hi⟩))
      · by_cases two : F.card = 2
        · obtain ⟨a,b,_,rfl⟩ := Finset.card_eq_two.mp two
          obtain ⟨x,h,p,q⟩ := pairs a b; exact ⟨x,h,by simpa using And.intro p q⟩
        · by_cases nh : F.Nonempty
          · obtain ⟨a,ha⟩ := nh; obtain ⟨x,h,p,_⟩ := pairs a a
            exact ⟨x,h,fun i hi => (Finset.card_le_one.mp (by omega : F.card ≤ 1) a ha i hi) ▸ p⟩
          · obtain ⟨x,h⟩ := ne; exact ⟨x,h,fun i hi => (nh ⟨i,hi⟩).elim⟩
  obtain ⟨x,h,g⟩ := build Finset.univ; exact ⟨x,h,fun i => g i (Finset.mem_univ _)⟩

/-- All distinguished occurrences carry the same center, and so use its
single ternary absorption term. Witnesses for different pairs may be
different assignments. -/
theorem central_copies_hit {I : Type} [Fintype I] [Fintype A] {w : Op A m} {C : Set A}
    (center : IsCentral w C) {M : Alg (oneOpSig m) X} {f : I → X → A}
    (hom : ∀ i, AlgHom M (singleAlg w) (f i)) {R : Set X} (cl : IsSubuniverse M R) (ne : R.Nonempty)
    (pairs : ∀ i j, ∃ x ∈ R, f i x ∈ C ∧ f j x ∈ C) :
    ∃ x ∈ R, ∀ i, f i x ∈ C := by
  obtain ⟨_,_,_,_,t,h⟩ := central_ternary_absorbs center
  exact ternary_box_of_pairs hom t (fun _ => h) cl ne pairs

end ZhukCSP
