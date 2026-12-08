import ZhukCSP.DisjointStrongPins
import ZhukCSP.FiniteStrongBoxes
import ZhukCSP.SpanCongruenceBridges

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {P B C : Subalg X}

/-- Inside a smaller rooted parent, an occupied pin which excludes a
point of that parent remains a strict step with the very same ambient tag. -/
theorem strict_pin_trace (p : Strong P (Subalg.full X)) (b : Strong B (Subalg.full X))
    (le : P.elts ⊆ B.elts) {T σ} (e : StepAt T σ C B) (hit : (P.elts ∩ C.elts).Nonempty)
    (out : ∃ x ∈ P.elts, x ∉ C.elts) : StepAt T σ (P.meet C hit) P := by
  have eqn : P.meet B (hit.mono (Set.inter_subset_inter_right _ e.1.subset)) = P :=
    Subalg.ext (Set.inter_eq_left.mpr le)
  rcases strong_meet_step p b e hit with same | step
  · obtain ⟨x,hx,miss⟩ := out
    have inC := (Set.ext_iff.mp (congrArg Subalg.elts (same.trans eqn)) x).mpr hx
    exact (miss inC.2).elim
  · rw [eqn] at step; exact step

variable {I : Type} [Fintype I] {B U : I → Subalg X} {T : I → StrongType}
    {σ : I → Congruence (algebra X)}

/-- Keep every other child pin and both relevant parents. The two
single-deletion witnesses make both restrictions strict over this common parent. -/
theorem pair_of_obstructed_pins (base : ∀ i, Strong (B i) (Subalg.full X))
    (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i)) (miss : ¬ ∃ x, ∀ i, x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x ∈ (B k).elts, ∀ i, i ≠ k → x ∈ (U i).elts) {i j : I} (ne : i ≠ j) :
    ∃ P L H : Subalg X, Strong P (Subalg.full X) ∧ StepAt (T i) (σ i) L P ∧
      StepAt (T j) (σ j) H P ∧ ¬ (L.elts ∩ H.elts).Nonempty := by
  classical
  let V k := if k = i ∨ k = j then B k else U k
  choose x bx ux using deleted
  have vx (k) (sel : k = i ∨ k = j) (l) : x k ∈ (V l).elts := by
    dsimp only [V]; split_ifs with h
    · by_cases same : l = k
      · subst l; exact bx k
      · exact (edge l).1.subset (ux k l same)
    · exact ux k l (fun e => h (e ▸ sel))
  have hV : ∀ k, Strong (V k) (Subalg.full X) := by
    intro k; dsimp only [V]; split_ifs
    · exact base k
    · exact .cons ⟨_,edge k⟩ (base k)
  let P := Subalg.familyMeet V ⟨x i,vx i (Or.inl rfl)⟩
  have root : Strong P (Subalg.full X) := strong_family_meet V hV _
  have sub (k) (sel : k = i ∨ k = j) : P.elts ⊆ (B k).elts := fun _ hp => by
    simpa only [V,ite_eq_left sel] using hp k
  have apart (k) : x k ∉ (U k).elts := by
    intro hk; exact miss ⟨x k,fun l => by by_cases h : l = k; exact h ▸ hk; exact ux k l h⟩
  have li : (P.elts ∩ (U i).elts).Nonempty := ⟨x j,vx j (Or.inr rfl),ux j i ne⟩
  have lj : (P.elts ∩ (U j).elts).Nonempty := ⟨x i,vx i (Or.inl rfl),ux i j ne.symm⟩
  refine ⟨P,P.meet _ li,P.meet _ lj,root,
    strict_pin_trace root (base i) (sub i (Or.inl rfl)) (edge i) li ⟨_,vx i (Or.inl rfl),apart i⟩,
    strict_pin_trace root (base j) (sub j (Or.inr rfl)) (edge j) lj ⟨_,vx j (Or.inr rfl),apart j⟩,?_⟩
  rintro ⟨z,⟨pz,zi⟩,_,zj⟩
  apply miss; refine ⟨z,fun k => ?_⟩
  by_cases h : k = i ∨ k = j
  · rcases h with rfl | rfl; exact zi; exact zj
  · simpa only [V,ite_eq_right h] using pz k

/-- Lemma 89 and the pairwise form of Theorem 21, including the precise
congruence agreement required to descend a bridge to different coordinates. -/
theorem obstructed_pin_pair (base : ∀ i, Strong (B i) (Subalg.full X))
    (edge : ∀ i, StepAt (T i) (σ i) (U i) (B i)) (miss : ¬ ∃ x, ∀ i, x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x ∈ (B k).elts, ∀ i, i ≠ k → x ∈ (U i).elts) {i j : I} (ne : i ≠ j) :
    PinAlternatives (T i) (T j) ∧ ∀ t u, T i = .factor t → T j = .factor u →
      ∃ ω : Congruence (algebra X), (∀ x y, ω.r x y → ((σ i).r x y ↔ (σ j).r x y)) ∧
        ∃ x y, ω.r x y ∧ ¬ (σ i).r x y := by
  obtain ⟨P,L,H,root,a,b,dis⟩ := pair_of_obstructed_pins base edge miss deleted ne
  refine ⟨disjoint_pin_types a b dis,fun t u ei ej => ?_⟩
  rw [ei] at a; rw [ej] at b
  exact ⟨_,disjoint_factor_agreement root.tagged.some a b dis⟩

end ZhukCSP.Simplified

