import ZhukCSP.TaylorAbsorption
import Mathlib.Data.Fintype.Powerset

namespace ZhukCSP

def coordinateAlg (M : Alg S A) (I : Type) : Alg S (I → A) :=
  ⟨fun s x j => M.op s (fun i => x i j)⟩

theorem coordinate_eval (M : Alg S A) (t : Term S X) (x : X → I → A) (j : I) :
    t.eval (coordinateAlg M I) x j = t.eval M (fun i => x i j) := by
  induction t with
  | var => rfl
  | app s _ ih => exact congrArg (M.op s) (funext ih)

/-- A symmetric subpower is invariant under every permutation of its coordinates. -/
structure SymmetricPower (M : Alg S A) (I : Type) (R : Set (I → A)) : Prop where
  ne : R.Nonempty
  closed : IsSubuniverse (coordinateAlg M I) R
  perm : ∀ x ∈ R, ∀ e : Equiv.Perm I, x ∘ e ∈ R

namespace SymmetricPower

def Hits (R : Set (I → A)) (U : Set A) (J : Finset I) :=
  ∃ x ∈ R, ∀ j ∈ J, x j ∈ U

/-- Given enough good coordinates, move the exceptional position to distinct
places in the inputs of an absorbing term and gain one more good coordinate. -/
theorem fill [Fintype I] {M : Alg S A} {R : Set (I → A)} (H : SymmetricPower M I R)
    {U : Set A} {k : Nat} (abs : Absorbs M k U Set.univ) {J : Finset I}
    (large : k ≤ J.card) (hit : Hits R U J) : Hits R U Finset.univ := by
  classical
  obtain ⟨K,hK,hmax⟩ := Finite.exists_le_maximal (p := Hits R U) hit
  have incl : J ⊆ K := hK
  obtain ⟨x,hx,hgood⟩ := hmax.1
  suffices K = Finset.univ by exact this ▸ hmax.1
  by_contra small
  obtain ⟨z, hz⟩ := Classical.not_forall.mp (fun h => small (Finset.eq_univ_iff_forall.mpr h))
  obtain ⟨kpos,_,closed,_,t,ht⟩ := abs
  obtain ⟨e⟩ : Nonempty (Fin k ↪ ↥K) := Function.Embedding.nonempty_iff_card_le.mpr
    (by simpa using large.trans (Finset.card_le_card incl))
  let y (i : Fin k) := x ∘ Equiv.swap z (e i).val
  have hy : ∀ i, y i ∈ R := fun _ => H.perm x hx _
  have next : Hits R U (insert z K) := by
    refine ⟨_,term_closed H.closed t y hy,fun j hj => ?_⟩
    rw [coordinate_eval]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply term_closed closed
      intro i; simpa [y] using hgood _ (e i).property
    · have jz : j ≠ z := fun h => hz (h ▸ hj)
      by_cases he : ∃ i, (e i).val = j
      · obtain ⟨i,rfl⟩ := he
        apply ht _ i (fun _ => Set.mem_univ _)
        intro l hl
        have diff : (e i).val ≠ (e l).val := fun h => hl (e.injective (Subtype.ext h)).symm
        simpa [y,Equiv.swap_apply_of_ne_of_ne jz diff] using hgood _ hj
      · apply term_closed closed
        intro l
        have diff : j ≠ (e l).val := fun h => he ⟨l,h.symm⟩
        simpa [y,Equiv.swap_apply_of_ne_of_ne jz diff] using hgood _ hj
  exact hz (hmax.2 next (Finset.subset_insert _ _) (Finset.mem_insert_self ..))

/-- With sufficiently many symmetric positions, every proper absorber forces
a tuple supported in some proper subuniverse. The second absorber consists
of possible entries just outside a maximal block of good coordinates. -/
theorem absorber_descent [Fintype I] {M : Alg S A} {R : Set (I → A)}
    (H : SymmetricPower M I R) (onto : ∀ j a, ∃ x ∈ R, x j = a)
    (bound : ∀ U : Set A, Absorbing M U Set.univ → ∃ k ≤ b, Absorbs M k U Set.univ)
    (size : 2*b ≤ Fintype.card I) {U : Set A} (hu : Absorbing M U Set.univ)
    (ne : U.Nonempty) (proper : U ≠ Set.univ) :
    ∃ D : Set A, D ≠ Set.univ ∧ IsSubuniverse M D ∧ Hits R D Finset.univ := by
  classical
  obtain ⟨k,hkb,abs⟩ := bound U hu
  obtain ⟨J,_,hm⟩ := Finite.exists_le_maximal (p := Hits R U)
    (show Hits R U ∅ from ⟨H.ne.choose,H.ne.choose_spec,by simp⟩)
  by_cases large : k ≤ J.card
  · exact ⟨U,proper,abs.2.2.1,H.fill abs large hm.1⟩
  have small : J ≠ Finset.univ := by intro e; simp [e] at large; omega
  obtain ⟨z,hz⟩ := Classical.not_forall.mp (fun h => small (Finset.eq_univ_iff_forall.mpr h))
  let D : Set A := {a | ∃ x ∈ R, (∀ j ∈ J, x j ∈ U) ∧ x z = a}
  have closed : IsSubuniverse M D := by
    intro s x hx
    choose y hy good val using hx
    exact ⟨_,H.closed s y hy,fun j hj => abs.2.2.1 s _ (fun i => good i j hj),
      congrArg (M.op s) (funext val)⟩
  have disj : D ≠ Set.univ := by
    intro full
    obtain ⟨a,ha⟩ := ne
    obtain ⟨x,hx,g,v⟩ := (show a ∈ D from full.symm ▸ Set.mem_univ a)
    have h : Hits R U (insert z J) := ⟨x,hx,fun j hj => (Finset.mem_insert.mp hj).elim
      (fun e => e ▸ v.symm ▸ ha) (g j)⟩
    exact hz (hm.2 h (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  obtain ⟨kp,hsub,hc,hall,t,ht⟩ := abs
  have ad : Absorbing M D Set.univ := by
    refine ⟨k,kp,Set.subset_univ _,closed,hall,t,?_⟩
    intro x i _ hx
    have lift (l : Fin k) : ∃ y ∈ R, y z = x l ∧ (l ≠ i → ∀ j ∈ J, y j ∈ U) := by
      by_cases e : l = i
      · obtain ⟨y,hy,h⟩ := onto z (x l); exact ⟨y,hy,h,fun hn => (hn e).elim⟩
      · obtain ⟨y,hy,g,h⟩ := hx l e; exact ⟨y,hy,h,fun _ => g⟩
    choose y hy val good using lift
    refine ⟨_,term_closed H.closed t y hy,fun j hj => ?_,?_⟩
    · rw [coordinate_eval]; exact ht _ i (fun _ => Set.mem_univ _) (fun l hl => good l hl j hj)
    · rw [coordinate_eval,funext val]
  obtain ⟨l,hl,al⟩ := bound D ad
  apply Exists.intro D
  refine ⟨disj,closed,H.fill al (J := Jᶜ) (by rw [Finset.card_compl]; omega) ?_⟩
  obtain ⟨x,hx,g⟩ := hm.1
  refine ⟨x,hx,fun j hj => ⟨x ∘ Equiv.swap z j,H.perm x hx _,fun i hi => ?_,by simp⟩⟩
  have iz : i ≠ z := fun e => hz (e ▸ hi)
  have ij : i ≠ j := fun e => Finset.mem_compl.mp hj (e ▸ hi)
  simpa [Equiv.swap_apply_of_ne_of_ne iz ij] using g i hi

end SymmetricPower
end ZhukCSP
