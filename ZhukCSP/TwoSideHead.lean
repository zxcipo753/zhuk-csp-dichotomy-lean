import ZhukCSP.ForkFiberRepair

namespace ZhukCSP.StrategyCarrier.Span

variable {A B C : StrategyCarrier m} (S : Span A B) {i : C → A}

/-- Move the inner left coordinate into the first block while retaining
both terminal pins on the outer coordinates. -/
theorem move_inner (ih : Descent m (t+s)) (F : AffineFlag C s) (G : AffineFlag B t)
    (hi : Hom C A i) (inj : Function.Injective i) {K} (typed : Block K A (Set.range i))
    (seed : S.Meets (i '' F.before) G.before) (corner : S.Corners (i '' F.chosen) G.chosen) :
    ∃ z : S.fork, S.lo z ∈ i '' F.chosen ∧ S.ro z ∈ G.chosen ∧ S.li z ∈ Set.range i := by
  obtain ⟨z,⟨a,ha,ea⟩,hb⟩ := corner
  obtain ⟨P,j,l,hj,_,tj,gl,comm,lift⟩ := pullback_step S.lo_good hi inj typed ⟨z,a,ea.symm⟩
  obtain ⟨p,jp,lp⟩ := lift z a ea.symm
  let r := S.ro ∘ j
  have gj : Admissible j := .block hj tj
  have la : l p ∈ F.chosen := lp ▸ ha
  have rb : r p ∈ G.chosen := (congrArg (fun w => S.ro w ∈ G.chosen) jp).mpr hb
  obtain ⟨H,before,chosen⟩ := F.pairPull G gl (.comp S.ro_good gj)
    ⟨p,F.chosen_before la,G.chosen_before rb⟩
  have hp := (chosen p).mpr ⟨la,rb⟩
  have finish (x y : P) (hx : x ∈ H.chosen) (hy : S.li (j y) ∈ Set.range i)
      (crossed : S.cross (j x) (j y)) : ∃ z : S.fork,
      S.lo z ∈ i '' F.chosen ∧ S.ro z ∈ G.chosen ∧ S.li z ∈ Set.range i := by
    obtain ⟨u,ul,ur,ui,_⟩ := S.cross_fork crossed
    have pins := (chosen x).mp hx
    exact ⟨u,⟨l x,pins.1,(ul.trans (comm x)).symm⟩,ur ▸ pins.2,ui ▸ hy⟩
  by_cases k : K = .linear
  · subst K
    let d := S.shift z
    have ld : S.left d ∈ Set.range i := S.shift_left_mem typed z ⟨a,ea⟩
    obtain ⟨v,ev⟩ := ld
    obtain ⟨q,jq,_⟩ := lift (S.diag d) v ev.symm
    have hq : S.li (j q) ∈ Set.range i := (congrArg S.li jq) ▸ ⟨v,ev⟩
    have cross : S.cross (j q) (j p) := jq ▸ jp ▸ S.shift_cross z
    obtain ⟨x,y,hx,hy,h⟩ := S.affine_repair ih gj H typed hp hq cross
    exact finish x y hx hy h
  · obtain ⟨u,⟨v,hv,ev⟩,bu⟩ := seed
    obtain ⟨q,jq,lq⟩ := lift (S.diag u) v ev.symm
    have bq := (before q).mpr ⟨lq ▸ hv,(congrArg (fun w => S.ro w ∈ G.before) jq).mpr bu⟩
    obtain ⟨x,hx,h⟩ := S.nonlinear_repair k gj H typed hp
      ⟨q,bq,(congrArg S.li jq) ▸ ⟨v,ev⟩⟩
    exact finish x x hx h (S.cross_refl _)

/-- Restrict the original rows on their left coordinate. The resulting
edge relation includes precisely the old edges at values of the embedding. -/
theorem restrict_left (hi : Hom C A i) (inj : Function.Injective i) {K}
    (typed : Block K A (Set.range i)) (hit : ∃ x a, S.left x = i a) :
    ∃ T : Span C B, ∀ a b, T.edge a b ↔ S.edge (i a) b := by
  obtain ⟨P,j,l,hj,_,tj,gl,comm,lift⟩ := pullback_step S.leftMap hi inj typed hit
  let T : Span C B := ⟨P,l,S.right ∘ j,gl,.comp S.rightMap (.block hj tj)⟩
  refine ⟨T,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨x,h,e⟩
    exact ⟨j x,(comm x).trans (congrArg i h),e⟩
  · rintro ⟨x,h,e⟩
    obtain ⟨y,jy,ly⟩ := lift x a h
    exact ⟨y,ly,(congrArg S.right jy).trans e⟩

end ZhukCSP.StrategyCarrier.Span
