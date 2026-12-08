import ZhukCSP.SplitLossAnchor

namespace ZhukCSP.Simplified.OccurrenceSplit

variable {I : Type} [Fintype I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {u : I} {F : Factor (Y u)} (S : OccurrenceSplit Y u F)

/-- Compare the original pin with the first lost coordinate. The joined
instance retains the entire original solution relation on its diagonal. -/
theorem compare_joined_pins (B P : ∀ i, Subalg (Y i))
    (br : ∀ i, Strong (B i) (Subalg.full (Y i))) (pr : ∀ i, Strong (P i) (Subalg.full (Y i)))
    (bp : ∀ i, (B i).elts ⊆ (P i).elts) (z y : I) {U : Subalg (Y z)} {G : Subalg (Y y)}
    {T K ξ ν} (pin : StepAt T ξ U (B z)) (step : StepAt K ν G (P y)) (bg : (B y).elts ⊆ G.elts)
    (R : Subalg S.world) (mem : ∀ w, w ∈ R.elts ↔ S.inside B w ∧ S.coord z w ∈ U.elts)
    (start : ∃ o, S.inside B (S.embed o)) (old : S.aligned R P) (dead : ¬ S.alignedPin R P y G) :
    PinAlternatives T K ∧ ∀ t, T = .factor t → t.matches (factorOfCongruence (Y y) ν).target ∧
      ∃ H : Bridge ξ ν, ∀ o, H.rel (S.coord z (S.embed o),S.coord z (S.embed o))
        (S.coord y (S.embed o),S.coord y (S.embed o)) := by
  obtain ⟨a,ba⟩ := start
  let _ : Nonempty S.joined := ⟨S.copy a⟩
  let lh : S.joined.Hom S.world S.left := fun _ _ => rfl
  let rh : S.joined.Hom S.original S.right := fun _ _ => rfl
  let f i := StrategyCarrier.hom_comp (S.coordHom i) lh
  let g i := StrategyCarrier.hom_comp (StrategyCarrier.hom_comp (S.coordHom i) S.embedHom) rh
  have sf i := (S.coord_onto i).comp S.left_onto
  have sg i := (S.onto i).comp S.right_onto
  let L := subdirectBox B f sf ⟨S.copy a,ba⟩
  let H := subdirectBox P g sg ⟨S.copy a,fun i => bp i (ba i)⟩
  have lr : Strong L (Subalg.full S.joined) := strong_family_meet _ (fun i => strong_pull (f i) (sf i) (br i)) _
  have hr : Strong H (Subalg.full S.joined) := strong_family_meet _ (fun i => strong_pull (g i) (sg i) (pr i)) _
  let V := L.meet H ⟨S.copy a,ba,fun i => bp i (ba i)⟩
  obtain ⟨o,po,w,rw,eqn⟩ := old
  have inR := (mem w).mp rw
  let j : S.joined := ⟨(w,o),eqn⟩
  have cmp := split_pin_comparison (f z) (sf z) (g y) (sg y) (strong_meet_root lr hr _) (br z) (pr y)
    pin step (P := V) (fun _ h => h.1 z) (fun _ h => h.2 y)
    ⟨j,⟨inR.1,po⟩,inR.2⟩ ⟨S.copy a,⟨ba,fun i => bp i (ba i)⟩,bg (ba y)⟩
    (fun ⟨j,hj,uz,gy⟩ => dead ⟨S.right j,hj.2,gy,S.left j,(mem _).mpr ⟨hj.1,uz⟩,j.property⟩)
  exact ⟨cmp.1,fun t ht => by obtain ⟨ty,H,diag⟩ := cmp.2 t ht; exact ⟨ty,H,fun o => diag (S.copy o)⟩⟩

end ZhukCSP.Simplified.OccurrenceSplit
