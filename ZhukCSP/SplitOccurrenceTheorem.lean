import ZhukCSP.JoinedPinLoss

namespace ZhukCSP.Simplified.OccurrenceSplit

variable {I : Type} [Fintype I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {u : I} {F : Factor (Y u)} (S : OccurrenceSplit Y u F)

/-- Lemma 39 on a split occurrence. All parents, the reduced witness and
the missing pinned solution refer to the original coordinates. The diagonal
of the bridge contains the unrestricted solution projection. -/
theorem pin_incidence (B : ∀ i, Subalg (Y i)) (br : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (z : I) {U : Subalg (Y z)} {T ξ} (pin : StepAt T ξ U (B z))
    (start : ∃ o, S.inside B (S.embed o))
    (miss : ¬ ∃ o, S.inside B (S.embed o) ∧ S.coord z (S.embed o) ∈ U.elts)
    (weak : ∃ w, S.inside B w ∧ S.coord z w ∈ U.elts) :
    (∀ k, T = .localStep k → ¬ LinearEquality F.target) ∧
    ∀ t, T = .factor t → t.matches F.target ∧ ∃ H : Bridge ξ F.kernel, ∀ o,
      H.rel (S.coord z (S.embed o),S.coord z (S.embed o)) (S.coord u (S.embed o),S.coord u (S.embed o)) := by
  classical
  obtain ⟨a,ba⟩ := start
  obtain ⟨w,bw,uw⟩ := weak
  let _ : Nonempty S.world := ⟨w⟩
  let A := subdirectBox B S.coordHom S.coord_onto ⟨w,bw⟩
  let R := A.meet (U.preimage (S.coordHom z) (S.coord_onto z)) ⟨w,bw,uw⟩
  have ar : Strong A (Subalg.full S.world) := strong_family_meet _ (fun i => strong_pull (S.coordHom i) (S.coord_onto i) (br i)) _
  have rr : Strong R (Subalg.full S.world) := strong_meet_root ar
    (strong_pull (S.coordHom z) (S.coord_onto z) (.cons ⟨ξ,pin⟩ (br z))) _
  by_cases early : S.aligned R B
  · exact S.compare_loss R rr B br z pin (fun _ h => h) early (fun ⟨o,bo,uo,_⟩ => miss ⟨o,bo,uo⟩)
  obtain ⟨o,ox⟩ := S.onto u (S.spare w)
  have top : S.aligned R (fun i => Subalg.full (Y i)) :=
    ⟨o,fun _ => trivial,w,⟨bw,uw⟩,congrArg F.map ox.symm⟩
  obtain ⟨P,y,G,K,ν,pr,path,edge,tail,old,bad⟩ := first_lost_coordinate B br (S.aligned R) top early
  have dead := fun h => bad ((S.aligned_update R P y G edge.1.subset).mpr h)
  have reach (v) (rv : v ∈ R.elts) : S.inside P v ∧ S.coord y v ∈ G.elts :=
    ⟨fun i => (path i).subset (rv.1 i),tail.subset (rv.1 y)⟩
  have joined := S.compare_joined_pins B P br pr (fun i => (path i).subset) z y pin edge tail.subset R
    (fun _ => Iff.rfl) ⟨a,ba⟩ old dead
  have localLoss := (S.compare_loss R rr P pr y edge reach old dead).1
  constructor
  · rintro k rfl
    rcases joined.1 with h | h | ⟨_,_,h,_⟩
    · exact localLoss _ h.2
    · exact localLoss _ h.2
    · cases h
  · rintro t rfl
    obtain ⟨ty,H,diag⟩ := joined.2 t rfl
    obtain ⟨_,s,_,rfl⟩ := (joined.1.resolve_left (by simp)).resolve_left (by simp)
    let G' := factorOfCongruence (Y y) ν
    have ker : G'.kernel = ν := congruence_ext_rel (factor_kernel_iff ν)
    obtain ⟨proper,L,det,orig,bd,fr,cls⟩ := edge
    have raw : StepAt (.factor .dividing) ν G (P y) :=
      ⟨proper,L,det,⟨orig.1,trivial⟩,bd,fr,cls⟩
    have typed : StepAt (.factor t) ν G (P y) := ker ▸ retag_dividing_step G' (ker.symm ▸ raw) ty
    obtain ⟨kind,J,dj⟩ := (S.compare_loss R rr P pr y typed reach old dead).2 t rfl
    have irr := (dividing_tag_star typed).1
    exact ⟨kind,H.comp J irr,fun o => (H.comp_diagonal J irr _ _).mpr ⟨_,diag o,dj o⟩⟩

end ZhukCSP.Simplified.OccurrenceSplit
