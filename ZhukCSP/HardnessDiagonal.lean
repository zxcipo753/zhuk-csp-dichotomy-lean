import ZhukCSP.HardnessSubpowers

namespace ZhukCSP

/-- Every nonempty symmetric subpower of sufficiently large prime arity has a diagonal. -/
def LargeDiagonal (M : Alg S A) (b : Nat) :=
  ∀ p : Nat, p.Prime → b < p → ∀ R : Set (Fin p → A),
    SymmetricPower M (Fin p) R → ∃ a, (fun _ => a) ∈ R

theorem taylor_large_diagonal [Fintype A] {M : Alg S A} (idem : M.Idem)
    (t : Term S (Fin m)) (tay : IsTaylor (fun x => t.eval M x)) : ∃ b, LargeDiagonal M b := by
  classical
  generalize eqn : Fintype.card A = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    let Good (D : Set A) (b : Nat) := ∀ p : Nat, p.Prime → b < p → ∀ R : Set (Fin p → A),
      SymmetricPower M (Fin p) R → (∃ x ∈ R, ∀ j, x j ∈ D) → ∃ a, (fun _ => a) ∈ R
    have localB (D : Set A) : ∃ b, D ≠ Set.univ → IsSubuniverse M D → Good D b := by
      by_cases hd : D ≠ Set.univ ∧ IsSubuniverse M D
      · have card : Fintype.card D < n := by
          rw [← eqn]
          apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          exact fun sur => hd.1 (Set.eq_univ_iff_forall.mpr (fun a =>
            let ⟨d,e⟩ := sur a; e ▸ d.property))
        obtain ⟨b,hb⟩ := ih _ card (subset_idem idem hd.2) (subset_taylor hd.2 t tay) rfl
        refine ⟨b,fun _ _ p hp h R H hit => ?_⟩
        obtain ⟨a,ha⟩ := hb p hp h _ (H.restrictTo hd.2 hit)
        exact ⟨a.val,ha⟩
      · exact ⟨0,fun pr hc => (hd ⟨pr,hc⟩).elim⟩
    choose f hf using localB
    let b := Finset.univ.sup f
    have descend (D : Set A) (pr : D ≠ Set.univ) (hc : IsSubuniverse M D) : Good D b :=
      fun p hp h => hf D pr hc p hp ((Finset.le_sup (Finset.mem_univ D)).trans_lt h)
    by_cases simple : IsSimpleAlg M
    · have bounds (U : Set A) : ∃ k, Absorbing M U Set.univ → Absorbs M k U Set.univ := by
        by_cases h : Absorbing M U Set.univ
        · exact ⟨h.choose,fun _ => h.choose_spec⟩
        · exact ⟨0,fun g => (h g).elim⟩
      choose k hk using bounds
      let c := Finset.univ.sup k
      have upper (U : Set A) : k U ≤ c := Finset.le_sup (Finset.mem_univ U)
      refine ⟨max b (max (2*c) n),fun p hp size R H => ?_⟩
      have pb : b < p := (le_max_left ..).trans_lt size
      have pn : n < p := ((le_max_right ..).trans (le_max_right ..)).trans_lt size
      have pc : 2*c ≤ p := (((le_max_left ..).trans (le_max_right ..)).trans_lt size).le
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nonempty A := ⟨H.ne.choose 0⟩
      by_cases onto : ∀ j a, ∃ x ∈ R, x j = a
      · by_cases free : ∀ U : Set A, Absorbing M U Set.univ → U.Nonempty → U = Set.univ
        · exact H.simple_constant idem t tay simple free hp (eqn ▸ pn) onto
        · push Not at free
          obtain ⟨U,ab,ne,pr⟩ := free
          obtain ⟨D,proper,hc,x,hx,g⟩ := H.absorber_descent onto
            (fun U h => ⟨k U,upper U,hk U h⟩) (by simpa using pc) ab ne pr
          exact descend D proper hc p hp pb R H ⟨x,hx,fun j => g j (Finset.mem_univ _)⟩
      · push Not at onto
        obtain ⟨j,a,missing⟩ := onto
        obtain ⟨hc,x,hx,g⟩ := H.coordinate_range j
        apply descend _ _ hc p hp pb R H ⟨x,hx,g⟩
        intro full
        obtain ⟨y,hy,e⟩ := (show a ∈ {a | ∃ x ∈ R, x j = a} from full.symm ▸ Set.mem_univ _)
        exact missing y hy e
    · unfold IsSimpleAlg at simple
      push Not at simple
      obtain ⟨θ,⟨a,d,had,ane⟩,⟨u,v,huv⟩⟩ := simple
      let Q := Quotient θ.toSetoid
      let q := Quotient.mk θ.toSetoid
      let _ : Fintype Q := Fintype.ofFinite _
      have card : Fintype.card Q < n := by
        rw [← eqn]
        exact Fintype.card_lt_of_surjective_not_injective q Quotient.mk_surjective
          (fun h => ane (h (Quotient.sound had)))
      obtain ⟨c,hc⟩ := ih _ card (quotient_idem idem θ) (quotient_taylor θ idem t tay) rfl
      refine ⟨max b c,fun p hp size R H => ?_⟩
      obtain ⟨z,x,hx,e⟩ := hc p hp ((le_max_right ..).trans_lt size) _
        (H.mapHom (quotient_hom θ))
      let D : Set A := {a | q a = z}
      have pr : D ≠ Set.univ := by
        intro full
        have all (a : A) : q a = z := show a ∈ D from full.symm ▸ Set.mem_univ _
        exact huv (Quotient.exact ((all u).trans (all v).symm))
      have sub : IsSubuniverse M D := by
        intro s y hy
        exact ((quotient_hom θ) s y).trans
          ((congrArg (θ.quotAlg.op s) (funext hy)).trans (quotient_idem idem θ s z))
      exact descend D pr sub p hp ((le_max_left ..).trans_lt size) R H
        ⟨x,hx,fun j => congrFun e j⟩

end ZhukCSP
