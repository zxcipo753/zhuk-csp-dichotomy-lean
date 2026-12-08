import ZhukCSP.OccurrenceSplitAlgebra

namespace ZhukCSP.Simplified.OccurrenceSplit

variable {I : Type} [Fintype I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {u : I} {F : Factor (Y u)} (S : OccurrenceSplit Y u F)

def alignedPin (R : Subalg S.world) (P : ∀ i, Subalg (Y i)) (y : I) (G : Subalg (Y y)) :=
  ∃ o, S.inside P (S.embed o) ∧ S.coord y (S.embed o) ∈ G.elts ∧
    ∃ w ∈ R.elts, F.map (S.spare w) = F.map (S.coord u (S.embed o))

omit [Fintype I] [∀ i, Nonempty (Y i)] in
theorem aligned_update [DecidableEq I] (R : Subalg S.world) (P : ∀ i, Subalg (Y i)) (y : I)
    (G : Subalg (Y y)) (sub : G.elts ⊆ (P y).elts) :
    S.aligned R (Function.update P y G) ↔ S.alignedPin R P y G := by
  have box (w) : S.inside (Function.update P y G) w ↔ S.inside P w ∧ S.coord y w ∈ G.elts := by
    constructor
    · intro h; have gy : S.coord y w ∈ G.elts := by simpa using h y
      refine ⟨fun i => ?_,gy⟩
      by_cases e : i=y
      · subst i; exact sub gy
      · simpa [Function.update_of_ne e] using h i
    · rintro ⟨h,gy⟩ i; by_cases e : i=y
      · subst i; simpa using gy
      · simpa [Function.update_of_ne e] using h i
  exact ⟨fun ⟨o,b,w⟩ => ⟨o,((box _).mp b).1,((box _).mp b).2,w⟩,
    fun ⟨o,b,gy,w⟩ => ⟨o,(box _).mpr ⟨b,gy⟩,w⟩⟩

/-- Choose the common anchor on the unrestricted occurrence quotient, then
compare the pin at the first loss with the actual incidence kernel. -/
theorem compare_loss [Nonempty S.world] (R : Subalg S.world) (rr : Strong R (Subalg.full S.world))
    (P : ∀ i, Subalg (Y i)) (root : ∀ i, Strong (P i) (Subalg.full (Y i)))
    (y : I) {G : Subalg (Y y)} {K ν} (pin : StepAt K ν G (P y))
    (cap : ∀ w ∈ R.elts, S.inside P w ∧ S.coord y w ∈ G.elts)
    (old : S.aligned R P) (dead : ¬ S.alignedPin R P y G) :
    (∀ k, K = .localStep k → ¬ LinearEquality F.target) ∧
    ∀ t, K = .factor t → t.matches F.target ∧
      ∃ H : Bridge ν F.kernel, ∀ o, H.rel (S.coord y (S.embed o),S.coord y (S.embed o))
        (S.coord u (S.embed o),S.coord u (S.embed o)) := by
  obtain ⟨o₀,po,w₀,rw,eq⟩ := old
  let _ : Nonempty S.original := ⟨o₀⟩
  let _ : Nonempty F.target := ⟨F.map (S.spare w₀)⟩
  let coord i := StrategyCarrier.hom_comp (S.coordHom i) S.embedHom
  let ho := StrategyCarrier.hom_comp F.hom (coord u)
  let hs := StrategyCarrier.hom_comp F.hom S.spareHom
  let H := subdirectBox P coord S.onto ⟨o₀,po⟩
  have hr : Strong H (Subalg.full S.original) := strong_family_meet _ (fun i => strong_pull (coord i) (S.onto i) (root i)) _
  let L := R.image hs; let M := H.image ho
  obtain ⟨E,e,er,ee,⟨b,rb,eb⟩,a,pa,ea⟩ := strong_common_anchor
    (forward_strong_root hs (F.onto.comp S.spare_onto) rr) (forward_strong_root ho (F.onto.comp (S.onto u)) hr)
    (show (L.elts ∩ M.elts).Nonempty from ⟨_,⟨w₀,rw,eq⟩,o₀,po,rfl⟩)
  let A := subdirectBox P S.coordHom S.coord_onto ⟨S.embed o₀,po⟩
  have ar : Strong A (Subalg.full S.world) := strong_family_meet _ (fun i => strong_pull (S.coordHom i) (S.coord_onto i) (root i)) _
  let Z := E.preimage hs (F.onto.comp S.spare_onto)
  have eb' : b ∈ Z.elts := (Set.ext_iff.mp ee _).mpr eb
  let V := A.meet Z ⟨b,(cap b rb).1,eb'⟩
  have vr : Strong V (Subalg.full S.world) := strong_meet_root ar (strong_pull hs (F.onto.comp S.spare_onto) er) _
  have inside (v) (hv : v ∈ V.elts) : S.coord y v ∈ (P y).elts := hv.1 y
  have takePin : ∃ v ∈ V.elts, S.coord y v ∈ G.elts := ⟨b,⟨(cap b rb).1,eb'⟩,(cap b rb).2⟩
  have same (v) (hv : v ∈ V.elts) : F.map (S.spare v) = e := (Set.ext_iff.mp ee _).mp hv.2
  have reach : ∃ v ∈ V.elts, F.map (S.coord u v) = e :=
    ⟨S.embed a,⟨pa,(Set.ext_iff.mp ee _).mpr ((congrArg F.map (S.diagonal a)).trans ea)⟩,ea⟩
  have lost : ¬ ∃ v ∈ V.elts, S.coord y v ∈ G.elts ∧ F.map (S.coord u v) = e := by
    rintro ⟨v,vv,gv,ve⟩
    obtain ⟨o,rep⟩ := S.restore v (ve.trans (same v vv).symm)
    exact dead ⟨o,fun i => (rep i).symm ▸ vv.1 i,(rep y).symm ▸ gv,b,rb,
      eb.trans (ve.symm.trans (congrArg F.map (rep u).symm))⟩
  have star (v) (vv : v ∈ V.elts) := (same v vv) ▸ (F.star_iff _ _).mp (S.star v)
  constructor
  · rintro k rfl lin
    exact lost (fixed_anchor_local_lift (S.coordHom y) (S.coord_onto y)
      (StrategyCarrier.hom_comp F.hom (S.coordHom u)) lin vr (root y) pin inside takePin reach star)
  · rintro t rfl
    obtain ⟨ty,J,diag⟩ := fixed_anchor_factor_bridge (S.coordHom y) (S.coord_onto y) (S.coordHom u)
      (S.coord_onto u) F vr (root y) pin inside takePin E er ee reach lost star
    exact ⟨ty,J,fun o => diag (S.embed o)⟩

end ZhukCSP.Simplified.OccurrenceSplit
