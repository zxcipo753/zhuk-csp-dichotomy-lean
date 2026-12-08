import ZhukCSP.RectangularCoordinates

namespace ZhukCSP

def PairRelated {M : Alg S A} (θ : Congruence M) (x y : A × A) := θ.r x.1 y.1 ∧ θ.r x.2 y.2

/-- Compatible bridges between congruences as in §6.6. The projections
strictly extend the two congruences and membership detects their blocks. -/
structure Bridge {M : Alg S A} {N : Alg S B} (θ : Congruence M) (φ : Congruence N) where
  rel : A × A → B × B → Prop
  closed : Compatible (M.prod M) (N.prod N) rel
  stableL : ∀ {x x' y}, PairRelated θ x x' → rel x y → rel x' y
  stableR : ∀ {x y y'}, PairRelated φ y y' → rel x y → rel x y'
  left_dom : ∀ a b, θ.r a b → ∃ y, rel (a,b) y
  right_dom : ∀ a b, φ.r a b → ∃ x, rel x (a,b)
  strictL : ∃ x y, rel x y ∧ ¬ θ.r x.1 x.2
  strictR : ∃ x y, rel x y ∧ ¬ φ.r y.1 y.2
  detects : ∀ {x y}, rel x y → (θ.r x.1 x.2 ↔ φ.r y.1 y.2)

namespace Bridge

variable {M : Alg S A} {N : Alg S B} {O : Alg S C}
  {θ : Congruence M} {φ : Congruence N} {ψ : Congruence O}

def flip (F : Bridge θ φ) : Bridge φ θ where
  rel x y := F.rel y x
  closed s x y h := F.closed s y x h
  stableL := fun h g => F.stableR h g
  stableR := fun h g => F.stableL h g
  left_dom := F.right_dom
  right_dom := F.left_dom
  strictL := by obtain ⟨a,b,h,n⟩ := F.strictR; exact ⟨b,a,h,n⟩
  strictR := by obtain ⟨a,b,h,n⟩ := F.strictL; exact ⟨b,a,h,n⟩
  detects := fun h => (F.detects h).symm

theorem left_extension (F : Bridge θ φ) : StrictExtension θ (fun a b => ∃ y, F.rel (a,b) y) where
  closed := by
    intro s x y h; choose z hz using h
    exact ⟨(N.prod N).op s z,F.closed s (fun i => (x i,y i)) z hz⟩
  stable := by rintro a a' b b' aa bb ⟨v,h⟩; exact ⟨v,F.stableL ⟨aa,bb⟩ h⟩
  contains := F.left_dom
  strict := by obtain ⟨⟨a,b⟩,y,h,n⟩ := F.strictL; exact ⟨a,b,⟨y,h⟩,n⟩

/-- Zhuk 6.3. Both middle projections contain the least strict extension,
so composition has an off-congruence witness. -/
def comp (F : Bridge θ φ) (G : Bridge φ ψ) (irr : IrreducibleCongruence φ) : Bridge θ ψ := by
  let R (a : A × A) (c : C × C) := ∃ b, F.rel a b ∧ G.rel b c
  have both : ∃ a c, R a c ∧ ¬ θ.r a.1 a.2 ∧ ¬ ψ.r c.1 c.2 := by
    obtain ⟨b,d,h,miss⟩ := irr
    obtain ⟨a,ha⟩ := h _ F.flip.left_extension
    obtain ⟨c,hc⟩ := h _ G.left_extension
    exact ⟨a,c,⟨(b,d),ha,hc⟩,fun q => miss ((F.detects ha).mp q),
      fun q => miss ((G.detects hc).mpr q)⟩
  refine ⟨R,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s x y hx; choose z h1 h2 using hx
    exact ⟨(N.prod N).op s z,F.closed s x z h1,G.closed s z y h2⟩
  · rintro _ _ _ e ⟨v,h1,h2⟩; exact ⟨v,F.stableL e h1,h2⟩
  · rintro _ _ _ e ⟨v,h1,h2⟩; exact ⟨v,h1,G.stableR e h2⟩
  · intro u v e; obtain ⟨b,hb⟩ := F.left_dom u v e
    obtain ⟨c,hc⟩ := G.left_dom _ _ ((F.detects hb).mp e)
    exact ⟨c,b,hb,hc⟩
  · intro u v e; obtain ⟨b,hb⟩ := G.right_dom u v e
    obtain ⟨a,ha⟩ := F.right_dom _ _ ((G.detects hb).mpr e)
    exact ⟨a,b,ha,hb⟩
  · obtain ⟨a,c,h,g,_⟩ := both; exact ⟨a,c,h,g⟩
  · obtain ⟨a,c,h,_,g⟩ := both; exact ⟨a,c,h,g⟩
  · rintro _ _ ⟨b,h1,h2⟩; exact (F.detects h1).trans (G.detects h2)

theorem comp_diagonal (F : Bridge θ φ) (G : Bridge φ ψ) (irr : IrreducibleCongruence φ)
    (a : A) (c : C) : (F.comp G irr).rel (a,a) (c,c) ↔
      ∃ b, F.rel (a,a) (b,b) ∧ G.rel (b,b) (c,c) := by
  constructor
  · rintro ⟨⟨b,d⟩,hb,hd⟩
    have e := (F.detects hb).mp (θ.refl a)
    exact ⟨b,F.stableR ⟨φ.refl b,φ.symm e⟩ hb,G.stableL ⟨φ.refl b,φ.symm e⟩ hd⟩
  · rintro ⟨b,h,g⟩; exact ⟨(b,b),h,g⟩

end Bridge

end ZhukCSP
