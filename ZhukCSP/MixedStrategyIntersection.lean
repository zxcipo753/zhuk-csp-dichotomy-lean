import ZhukCSP.StrategyBlockBoxes

namespace ZhukCSP

theorem binary_pins_in_closed {I : Type} [Fintype I] {M : Alg S X} {U : Set X}
    (sub : IsSubuniverse M U) (ne : U.Nonempty) {C : I → Set X} {t : Term S (Fin 2)}
    (blocks : ∀ i, BinaryBlock M t (C i) Set.univ) (each : ∀ i, (U ∩ C i).Nonempty) :
    ∃ x ∈ U, ∀ i, x ∈ C i := by
  classical
  have partialHit (F : Finset I) : ∃ x ∈ U, ∀ i ∈ F, x ∈ C i := by
    induction F using Finset.induction_on with
    | empty => obtain ⟨a,ha⟩ := ne; exact ⟨a,ha,by simp⟩
    | insert i F _ ih =>
      obtain ⟨a,ha,old⟩ := ih
      obtain ⟨b,hb,new⟩ := each i
      let z : Fin 2 → X := ![a,b]
      refine ⟨t.eval M z,term_closed sub t z (Fin.forall_fin_two.mpr ⟨ha,hb⟩),?_⟩
      intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
      · apply (blocks _).absorbs z 0 (fun _ => trivial)
        intro k hk; fin_cases k <;> simp_all [z]
      · apply (blocks _).absorbs z 1 (fun _ => trivial)
        intro k hk; fin_cases k <;> simp_all [z]
  simpa using partialHit Finset.univ

/-- Zhuk 7.33 in the form used by 8.26. The pins share a type and have
a joint witness. Pairwise intersection with the extra block suffices as
soon as one of the two types is nonlinear. -/
theorem mixed_block_intersection {I : Type} [Fintype I] [Fintype X] {w : Op X (m+2)}
    (hw : SpecialWNU w) {K L : StrategyKind (m+2)} (mix : K ≠ .linear ∨ L ≠ .linear)
    {U : Set X} (hu : K.Block w U) (ne : U.Nonempty) {C : I → Set X}
    (hc : ∀ i, L.Block w (C i)) (joint : ∃ x, ∀ i, x ∈ C i) (each : ∀ i, (U ∩ C i).Nonempty) :
    ∃ x ∈ U, ∀ i, x ∈ C i := by
  let : Nonempty X := ne.to_subtype.map Subtype.val
  let B : Set X := {x | ∀ i, x ∈ C i}
  have nb : B.Nonempty := joint
  have hb := L.inter_family hw hc joint
  have swap {S T : Set X} (h : (S ∩ T).Nonempty) : (T ∩ S).Nonempty :=
    h.imp (fun _ hx => ⟨hx.2,hx.1⟩)
  cases L with
  | binary t => exact binary_pins_in_closed (K.closed hw.1.2.1 hu) ne hc each
  | central =>
    cases K with
    | binary t => exact binary_meets_center ⟨by decide,hu.subset,hu.closed,hu.ambient,t,hu.absorbs⟩ ne hb nb
    | central =>
      apply hit_with_one_more ne joint each
      exact central_family_hit (A := fun _ : Option I => X) (w := fun _ => w)
        (C := Option.elim' U C) (fun i => by cases i with | none => exact hu | some j => exact hc j)
        (M := singleAlg w) (f := fun _ => id) (fun _ _ _ => rfl)
    | pc => exact swap (strong_meets_pc_block hw (.inr hb) nb hu ne)
    | linear => exact swap (nonlinear_meets_sumFiber hw (.inl (.inr hb)) nb hu ne)
  | pc =>
    cases K with
    | binary t => exact strong_meets_pc_block hw (.inl ⟨by decide,hu.subset,hu.closed,hu.ambient,t,hu.absorbs⟩) ne hb nb
    | central => exact strong_meets_pc_block hw (.inr hu) ne hb nb
    | pc =>
      apply hit_with_one_more ne joint each
      exact pc_family_hit hw (C := Option.elim' U C)
        (fun i => by cases i with | none => exact hu | some j => exact hc j)
    | linear => exact swap (nonlinear_meets_sumFiber hw (.inr hb) nb hu ne)
  | linear =>
    cases K with
    | binary t => exact nonlinear_meets_sumFiber hw (.inl (.inl ⟨by decide,hu.subset,hu.closed,hu.ambient,t,hu.absorbs⟩)) ne hb nb
    | central => exact nonlinear_meets_sumFiber hw (.inl (.inr hu)) ne hb nb
    | pc => exact nonlinear_meets_sumFiber hw (.inr hu) ne hb nb
    | linear => exact (mix.elim (fun h => h rfl) (fun h => h rfl)).elim

end ZhukCSP
