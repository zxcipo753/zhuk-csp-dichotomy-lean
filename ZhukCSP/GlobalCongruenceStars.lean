import ZhukCSP.DividingCongruences

namespace ZhukCSP.Simplified

variable {M : Alg S A} {N : Alg S B} {f : A → B}

/-- Every strict stable extension of a pulled-back congruence descends:
its target relation is independent of both chosen representatives. -/
theorem extension_image (h : AlgHom M N f) (onto : Function.Surjective f) (θ : Congruence N)
    {P} (e : StrictExtension (θ.pull h) P) :
    StrictExtension θ (fun a b => ∃ x y, f x = a ∧ f y = b ∧ P x y) where
  closed := by
    intro s a b rows
    choose x y hx hy edge using rows
    exact ⟨_,_,(h s x).trans (congrArg (N.op s) (funext hx)),
      (h s y).trans (congrArg (N.op s) (funext hy)),e.closed s _ _ edge⟩
  stable := by
    rintro a a' b b' aa bb ⟨x,y,rfl,rfl,edge⟩
    obtain ⟨u,rfl⟩ := onto a'; obtain ⟨v,rfl⟩ := onto b'
    exact ⟨u,v,rfl,rfl,e.stable aa bb edge⟩
  contains := by
    intro a b eqn; obtain ⟨x,rfl⟩ := onto a; obtain ⟨y,rfl⟩ := onto b
    exact ⟨x,y,rfl,rfl,e.contains _ _ eqn⟩
  strict := by obtain ⟨x,y,edge,miss⟩ := e.strict; exact ⟨f x,f y,⟨x,y,rfl,rfl,edge⟩,miss⟩

theorem extension_preimage (h : AlgHom M N f) (onto : Function.Surjective f) (θ : Congruence N)
    {P} (e : StrictExtension θ P) : StrictExtension (θ.pull h) (fun a b => P (f a) (f b)) where
  closed := by
    intro s x y edges
    rw [h,h]; exact e.closed s _ _ edges
  stable := fun ha hb edge => e.stable ha hb edge
  contains := fun x y eqn => e.contains _ _ eqn
  strict := by
    obtain ⟨a,b,edge,miss⟩ := e.strict
    obtain ⟨x,rfl⟩ := onto a; obtain ⟨y,rfl⟩ := onto b
    exact ⟨x,y,edge,miss⟩

theorem star_pull_iff (h : AlgHom M N f) (onto : Function.Surjective f) (θ : Congruence N) (a b : A) :
    congruenceStar (θ.pull h) a b ↔ congruenceStar θ (f a) (f b) := by
  constructor
  · exact fun edge _ e => edge _ (extension_preimage h onto θ e)
  · intro edge P e
    obtain ⟨x,y,hx,hy,xy⟩ := edge _ (extension_image h onto θ e)
    exact e.stable (show θ.r (f x) (f a) by rw [hx]) (show θ.r (f y) (f b) by rw [hy]) xy

theorem irreducible_pull_iff (h : AlgHom M N f) (onto : Function.Surjective f) (θ : Congruence N) :
    IrreducibleCongruence (θ.pull h) ↔ IrreducibleCongruence θ := by
  refine ⟨fun ⟨a,b,star,miss⟩ => ⟨f a,f b,(star_pull_iff h onto θ a b).mp star,miss⟩,?_⟩
  rintro ⟨x,y,star,miss⟩
  obtain ⟨a,rfl⟩ := onto x; obtain ⟨b,rfl⟩ := onto y
  exact ⟨a,b,(star_pull_iff h onto θ a b).mpr star,miss⟩

theorem Factor.star_iff {X : StrategyCarrier m} (F : Factor X) (a b : X) :
    congruenceStar F.kernel a b ↔ congruenceStar (equalityCongruence (algebra F.target)) (F.map a) (F.map b) :=
  star_pull_iff F.hom F.onto (equalityCongruence (algebra F.target)) a b

theorem Factor.irreducible_iff {X : StrategyCarrier m} (F : Factor X) :
    IrreducibleCongruence F.kernel ↔ IrreducibleCongruence (equalityCongruence (algebra F.target)) :=
  irreducible_pull_iff F.hom F.onto (equalityCongruence (algebra F.target))

end ZhukCSP.Simplified
