import ZhukCSP.MixedStrongIntersection

namespace ZhukCSP.Simplified

variable {W X Y : StrategyCarrier m} {f : W → X} {g : W → Y}

/-- Lemma 88 on two quotient projections of the same witness algebra. The
diagonal of the resulting bridge is the saturation of the original joint image. -/
theorem span_kernel_bridge (hf : W.Hom X f) (hg : W.Hom Y g)
    (sf : Function.Surjective f) (sg : Function.Surjective g)
    (θ : Congruence (algebra X)) (φ : Congruence (algebra Y)) (ω : Congruence (algebra W))
    (agree : ∀ p q, ω.r p q → (θ.r (f p) (f q) ↔ φ.r (g p) (g q)))
    (diff : ∃ p q, ω.r p q ∧ ¬ θ.r (f p) (f q)) :
    ∃ H : Bridge θ φ, ∀ a b, H.rel (a,a) (b,b) ↔ ∃ p, θ.r a (f p) ∧ φ.r (g p) b := by
  let R (x : X × X) (y : Y × Y) := ∃ p q, θ.r x.1 (f p) ∧ θ.r x.2 (f q) ∧
    φ.r (g p) y.1 ∧ φ.r (g q) y.2 ∧ ω.r p q
  have detect {x y} (h : R x y) : θ.r x.1 x.2 ↔ φ.r y.1 y.2 := by
    obtain ⟨p,q,h₁,h₂,h₃,h₄,k⟩ := h
    exact ⟨fun e => φ.trans (φ.symm h₃) (φ.trans ((agree p q k).mp (θ.trans (θ.symm h₁) (θ.trans e h₂))) h₄),
      fun e => θ.trans h₁ (θ.trans ((agree p q k).mpr (φ.trans h₃ (φ.trans e (φ.symm h₄)))) (θ.symm h₂))⟩
  obtain ⟨p,q,k,ne⟩ := diff
  have off : R (f p,f q) (g p,g q) := ⟨p,q,θ.refl _,θ.refl _,φ.refl _,φ.refl _,k⟩
  let H : Bridge θ φ := {
    rel := R
    closed := by
      intro s x y h; choose u v l₁ l₂ r₁ r₂ e using h
      refine ⟨(algebra W).op s u,(algebra W).op s v,?_,?_,?_,?_,ω.compat s _ _ e⟩
      · rw [hf s]; exact θ.compat s _ _ l₁
      · rw [hf s]; exact θ.compat s _ _ l₂
      · rw [hg s]; exact φ.compat s _ _ r₁
      · rw [hg s]; exact φ.compat s _ _ r₂
    stableL := by rintro _ _ _ h ⟨u,v,l₁,l₂,r₁,r₂,e⟩
                  exact ⟨u,v,θ.trans (θ.symm h.1) l₁,θ.trans (θ.symm h.2) l₂,r₁,r₂,e⟩
    stableR := by rintro _ _ _ h ⟨u,v,l₁,l₂,r₁,r₂,e⟩
                  exact ⟨u,v,l₁,l₂,φ.trans r₁ h.1,φ.trans r₂ h.2,e⟩
    left_dom := by
      intro a b h; obtain ⟨u,rfl⟩ := sf a
      exact ⟨(g u,g u),u,u,θ.refl _,θ.symm h,φ.refl _,φ.refl _,ω.refl _⟩
    right_dom := by
      intro a b h; obtain ⟨u,rfl⟩ := sg a
      exact ⟨(f u,f u),u,u,θ.refl _,θ.refl _,φ.refl _,h,ω.refl _⟩
    strictL := ⟨_,_,off,ne⟩
    strictR := ⟨_,_,off,fun e => ne ((detect off).mpr e)⟩
    detects := fun h => detect h }
  exact ⟨H,fun _ _ => ⟨fun ⟨u,_,l,_,r,_,_⟩ => ⟨u,l,r⟩,fun ⟨u,l,r⟩ => ⟨u,u,l,l,r,r,ω.refl _⟩⟩⟩

/-- The common-witness square of any bridge is symmetric and contains every
ordered pair of its first projection on the diagonal of the pair relation. -/
theorem common_witness_square {M : Alg S A} {N : Alg S B} {θ : Congruence M} {φ : Congruence N}
    (H : Bridge θ φ) (irr : IrreducibleCongruence φ) :
    let K := H.comp H.flip irr
    (∀ x y, K.rel x y ↔ K.rel y x) ∧ (∀ x, K.rel x x ↔ ∃ u, H.rel x u) := by
  refine ⟨fun x y => ⟨fun ⟨u,h,g⟩ => ⟨u,g,h⟩,fun ⟨u,h,g⟩ => ⟨u,g,h⟩⟩,
    fun x => ⟨fun ⟨u,h,_⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,h,h⟩⟩⟩

end ZhukCSP.Simplified

