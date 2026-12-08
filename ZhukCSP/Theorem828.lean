import ZhukCSP.CutRowSpans

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Fintype A] {S F : StrategyStage V A m}
    {H : StrategyStage V A m → Prop} {R : Set (P → A)} {label : P → V}

/-- Lemma 8.28 at an arbitrary cut of a compatible relation. The
intermediate domains form a mixed four-type prefix, and subdirectness is
tested on the original relation at each stage. -/
theorem zhuk_8_28 (p : Prefix H S F) (sd : ∀ T, H T → T.SubdirectAt label R)
    (cl : S.ClosedAt label R) {C : (i : P) → Set (DomainAt F.domains (label i))}
    (lin : ∀ i, LinearStrategyBlock (F.op _) (C i))
    (a : (i : P) → DomainAt F.domains (label i)) (pin : ∀ i, a i ∈ C i) {b : P → A}
    (fb : S.Fits label b) (cut : Set P) (h1 : spliceTuple cut (fun i => (a i).val) b ∈ R)
    (h2 : b ∈ R) (h3 : spliceTuple cut b (fun i => (a i).val) ∈ R) :
    ∃ x : (i : P) → DomainAt F.domains (label i), (fun i => (x i).val) ∈ R ∧ ∀ i, x i ∈ C i := by
  classical
  cases isEmpty_or_nonempty P with
  | inl empty =>
    exact ⟨a,Subsingleton.elim b (fun i => (a i).val) ▸ h2,pin⟩
  | inr inhabited =>
    have affine (i) := (lin i).sumFiber (F.special _).1.2.1 ⟨a i,pin i⟩
    obtain ⟨_,L,lb,lc⟩ := p.exposedFlag cl sd affine cut
    obtain ⟨_,M,mb,mc⟩ := p.exposedFlag cl sd affine cutᶜ
    obtain ⟨x,hx,fx⟩ := (sd _ p.last).1
    let old := fits_mono label p.inside fx
    have seed : cutJoin cut (oldRow cut hx old) (oldRow cutᶜ hx old) :=
      ⟨oldRow ∅ hx old,fun _ _ => rfl,fun _ _ => rfl⟩
    have fa : S.Fits label (fun i => (a i).val) := fun i => p.inside.subset (a i).property
    have corners := cutJoin_corner cut fa fb h1 h2 h3
    have lpin : oldRow cut h1 (splice_fits cut fa fb) ∈ L.chosen := by
      apply (lc _).mpr
      intro i; exact ⟨a i,pin i,(ite_eq_left i.property).symm⟩
    have rpin : oldRow cutᶜ h3 (splice_fits cut fb fa) ∈ M.chosen := by
      apply (mc _).mpr
      intro i; exact ⟨a i,pin i,(ite_eq_right i.property).symm⟩
    obtain ⟨u,hu,v,hv,z,left,right⟩ := StrategyCarrier.zhuk_8_27 (cutJoin_closed cl cut)
      (cutJoin_subdirect cut) L M ⟨_,(lb _).mpr (fun i _ => fx i),_,(mb _).mpr (fun i _ => fx i),seed⟩
      lpin rpin corners
    have all (i) : ∃ c ∈ C i, c.val = (z.val i).val := by
      by_cases hi : i ∈ cut
      · obtain ⟨c,h,e⟩ := (lc _).mp hu ⟨i,hi⟩
        exact ⟨c,h,e.trans (congrArg Subtype.val (left i hi)).symm⟩
      · obtain ⟨c,h,e⟩ := (mc _).mp hv ⟨i,hi⟩
        exact ⟨c,h,e.trans (congrArg Subtype.val (right i hi)).symm⟩
    choose c h e using all
    exact ⟨c,(congrArg (· ∈ R) (funext e)).mpr z.property.1,h⟩

end ZhukCSP.StrategyStage
