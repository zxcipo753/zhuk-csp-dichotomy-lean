import ZhukCSP.StrongAnchorClasses
import ZhukCSP.SplitPinComparison
import ZhukCSP.StarBlockPinLifting

namespace ZhukCSP.Simplified

variable {W X Y : StrategyCarrier m} [Nonempty W] [Nonempty X] [Nonempty Y]
    {f : W → X} {g : W → Y} {P : Subalg W} {B U : Subalg X}

omit [Nonempty Y] in
/-- Local restrictions cannot remove an occupied diagonal label when every
possible split lies in the same linear star block. -/
theorem fixed_anchor_local_lift (hf : W.Hom X f) (sf : Function.Surjective f) (hg : W.Hom Y g)
    (lin : LinearEquality Y) (pr : Strong P (Subalg.full W)) (br : Strong B (Subalg.full X))
    {k σ} (pin : StepAt (.localStep k) σ U B) (inc : ∀ w ∈ P.elts, f w ∈ B.elts)
    (occupied : ∃ w ∈ P.elts, f w ∈ U.elts) {e : Y} (old : ∃ w ∈ P.elts, g w = e)
    (star : ∀ w ∈ P.elts, congruenceStar (equalityCongruence (algebra Y)) (g w) e) :
    ∃ w ∈ P.elts, f w ∈ U.elts ∧ g w = e := by
  let Q := U.preimage hf sf
  have hit : (P.elts ∩ Q.elts).Nonempty := occupied
  obtain ⟨δ,eqn,_⟩ := lin.2
  have bound (x) (hx : x ∈ P.elts) (y) (hy : y ∈ P.elts) :=
    (eqn (g x) (g y)).mp (δ.trans ((eqn _ _).mpr (star x hx)) (δ.symm ((eqn _ _).mpr (star y hy))))
  have same := local_pin_star_image hg lin pr (strong_pull hf sf br) inc (stepAt_pull hf sf pin) hit bound
  obtain ⟨w,⟨pw,uw⟩,eq⟩ := (Set.ext_iff.mp (congrArg Subalg.elts same) e).mpr old
  exact ⟨w,pw,uw,eq⟩

/-- Case 2 of Lemma 39 at a fixed strong quotient class. The first pin
lost on the path to the class has equality kernel on the quotient, since a
strictly larger congruence contains every occurring split pair. -/
theorem fixed_anchor_factor_bridge (hf : W.Hom X f) (sf : Function.Surjective f)
    (hg : W.Hom Y g) (sg : Function.Surjective g) (F : Factor Y)
    (pr : Strong P (Subalg.full W)) (br : Strong B (Subalg.full X)) {t ξ}
    (pin : StepAt (.factor t) ξ U B) (inc : ∀ w ∈ P.elts, f w ∈ B.elts)
    (occupied : ∃ w ∈ P.elts, f w ∈ U.elts) {e : F.target} (E : Subalg F.target)
    (er : Strong E (@Subalg.full m F.target ⟨e⟩)) (singleton : E.elts = {e})
    (old : ∃ w ∈ P.elts, F.map (g w) = e)
    (lost : ¬ ∃ w ∈ P.elts, f w ∈ U.elts ∧ F.map (g w) = e)
    (star : ∀ w ∈ P.elts, congruenceStar (equalityCongruence (algebra F.target)) (F.map (g w)) e) :
    t.matches F.target ∧ ∃ H : Bridge ξ F.kernel, ∀ w, H.rel (f w,f w) (g w,g w) := by
  let _ : Nonempty F.target := ⟨e⟩
  let h := StrategyCarrier.hom_comp F.hom hg
  let Q := P.meet (U.preimage hf sf) occupied
  let D := Q.image h
  have dis : ¬ (E.elts ∩ D.elts).Nonempty := by
    rintro ⟨a,ea,w,⟨pw,uw⟩,eq⟩
    exact lost ⟨w,pw,uw,eq.trans ((Set.ext_iff.mp singleton a).mp ea)⟩
  obtain ⟨L,G,K,ζ,path,_,edge,below,meet,absent⟩ := er.tagged.some.first_disjoint D dis
  have ge : e ∈ G.elts := below (singleton.symm ▸ Set.mem_singleton e)
  obtain ⟨w,⟨pw,uw⟩,wl⟩ : ∃ w ∈ Q.elts, F.map (g w) ∈ L.elts := by
    obtain ⟨_,la,w,qw,rfl⟩ := meet; exact ⟨w,qw,la⟩
  obtain ⟨u,pu,ue⟩ := old
  have ug : F.map (g u) ∈ G.elts := ue.symm ▸ ge
  let Z := P.meet (L.preimage h (F.onto.comp sg)) ⟨w,pw,wl⟩
  have zr : Strong Z (Subalg.full W) := strong_meet_root pr (strong_pull h (F.onto.comp sg) path.strong) _
  have dead : ¬ ∃ v ∈ Z.elts, f v ∈ U.elts ∧ F.map (g v) ∈ G.elts :=
    fun ⟨v,vz,uv,gv⟩ => absent ⟨_,gv,v,⟨vz.1,uv⟩,rfl⟩
  have cmp := split_pin_comparison hf sf hg sg zr br (strong_pull F.hom F.onto path.strong)
    pin (stepAt_pull F.hom F.onto edge) (fun v vz => inc v vz.1) (fun _ vz => vz.2)
    ⟨w,⟨pw,wl⟩,uw⟩ ⟨u,⟨pu,edge.1.subset ug⟩,ug⟩ dead
  obtain ⟨v,_,_,rfl⟩ := (cmp.1.resolve_left (by simp)).resolve_left (by simp)
  have small (a b) (ab : ζ.r a b) : a=b := by
    by_contra ne
    have we : ζ.r (F.map (g w)) e := star w pw ζ.r
      ⟨ζ.compat,fun (h₁ : _ = _) (h₂ : _ = _) r => h₁ ▸ h₂ ▸ r,
        fun a b (eq : a=b) => eq ▸ ζ.refl _,⟨a,b,ab,ne⟩⟩
    exact dead ⟨w,⟨pw,wl⟩,uw,factor_pin_stable edge wl ge we⟩
  have eqn : ζ.pull F.hom = F.kernel := congruence_ext_rel (fun a b =>
    ⟨fun s => small _ _ s,fun (s : F.map a = F.map b) => (congrArg (ζ.r (F.map a)) s).mp (ζ.refl _)⟩)
  obtain ⟨ty,H,diag⟩ := eqn ▸ cmp.2 t rfl
  exact ⟨DividingType.transfer ty (F.irreducible_iff.mp
    (eqn ▸ (dividing_tag_star (stepAt_pull F.hom F.onto edge)).1))
    ((factorOfCongruence Y F.kernel).linear_iff_of_kernel F (factor_kernel_iff F.kernel)),H,diag⟩

end ZhukCSP.Simplified
