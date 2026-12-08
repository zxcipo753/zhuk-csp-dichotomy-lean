import ZhukCSP.CrossingDividingPins
import ZhukCSP.RelativeObstructionBridges

namespace ZhukCSP.Simplified

variable {W X Y : StrategyCarrier m} [Nonempty W] [Nonempty X] [Nonempty Y]
    {f : W → X} {g : W → Y} {P : Subalg W} {B U : Subalg X} {C V : Subalg Y}

/-- Compare two incompatible restrictions over an occupied strong witness
parent. The resulting bridge contains the projections of every unrestricted
witness on its diagonal. -/
theorem split_pin_comparison (hf : W.Hom X f) (sf : Function.Surjective f)
    (hg : W.Hom Y g) (sg : Function.Surjective g)
    (pr : Strong P (Subalg.full W)) (br : Strong B (Subalg.full X)) (cr : Strong C (Subalg.full Y))
    {T K ξ ν} (a : StepAt T ξ U B) (b : StepAt K ν V C)
    (pB : ∀ w ∈ P.elts, f w ∈ B.elts) (pC : ∀ w ∈ P.elts, g w ∈ C.elts)
    (l : ∃ w ∈ P.elts, f w ∈ U.elts) (r : ∃ w ∈ P.elts, g w ∈ V.elts)
    (miss : ¬ ∃ w ∈ P.elts, f w ∈ U.elts ∧ g w ∈ V.elts) :
    PinAlternatives T K ∧ ∀ t, T = .factor t →
      t.matches (factorOfCongruence Y ν).target ∧ ∃ H : Bridge ξ ν, ∀ w, H.rel (f w,f w) (g w,g w) := by
  obtain ⟨x,px,ux⟩ := l; obtain ⟨y,py,vy⟩ := r
  let L := U.preimage hf sf; let G := V.preimage hg sg
  have hl : (P.elts ∩ L.elts).Nonempty := ⟨x,px,ux⟩
  have hr : (P.elts ∩ G.elts).Nonempty := ⟨y,py,vy⟩
  have sl := strict_pin_trace pr (strong_pull hf sf br) pB (stepAt_pull hf sf a) hl
    ⟨y,py,fun uy => miss ⟨y,py,uy,vy⟩⟩
  have sr := strict_pin_trace pr (strong_pull hg sg cr) pC (stepAt_pull hg sg b) hr
    ⟨x,px,fun vx => miss ⟨x,px,ux,vx⟩⟩
  have dis : ¬ ((P.meet L hl).elts ∩ (P.meet G hr).elts).Nonempty :=
    fun ⟨w,⟨pw,uw⟩,_,vw⟩ => miss ⟨w,pw,uw,vw⟩
  refine ⟨disjoint_pin_types sl sr dis,?_⟩
  rintro t rfl
  let F := (factorOfCongruence Y ν).precomp hg sg
  have fk : F.kernel = ν.pull hg := congruence_ext_rel (fun a b => factor_kernel_iff ν (g a) (g b))
  have retag := crossing_dividing_type pr pr sr sl
    (hr.mono (fun _ h => ⟨h,h.1⟩)) (hl.mono (fun _ h => ⟨h.1,h⟩)) (fun h => dis (Set.inter_comm .. ▸ h))
  have pair := disjoint_factor_agreement pr.tagged.some sl retag dis
  obtain ⟨H,diag⟩ := span_kernel_bridge hf hg sf sg ξ ν pr.tagged.some.kernel pair.1 pair.2
  exact ⟨F.step_matches (fk.symm ▸ retag),H,fun w => (diag _ _).mpr ⟨w,ξ.refl _,ν.refl _⟩⟩

end ZhukCSP.Simplified
