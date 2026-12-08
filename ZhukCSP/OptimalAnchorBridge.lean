import ZhukCSP.OptimalBridges

namespace ZhukCSP.Bridge

variable {M : Alg S A} {θ : Congruence M}

/-- The self-bridge in Case 2 of 9.13. Its right pair lies in the least
strict extension, and its first entries satisfy the old diagonal relation. -/
def anchorBridge (F : Bridge θ θ) (refl : ReflexiveBridge F) (irr : IrreducibleCongruence θ) : Bridge θ θ := by
  let R (x y : A × A) := (∃ t, F.rel x t ∧ F.rel y t) ∧
    F.rel (x.1,x.1) (y.1,y.1) ∧ congruenceStar θ y.1 y.2
  have diag (a b : A) (h : congruenceStar θ a b) : R (a,b) (a,b) := by
    obtain ⟨t,ht⟩ := h _ F.left_extension
    exact ⟨⟨t,ht,ht⟩,refl a,h⟩
  have strict : ∃ x y : A × A, R x y ∧ ¬ θ.r x.1 x.2 := by
    obtain ⟨a,b,ab,sep⟩ := irr
    exact ⟨(a,b),(a,b),diag a b ab,sep⟩
  have strictR : ∃ x y : A × A, R x y ∧ ¬ θ.r y.1 y.2 := by
    obtain ⟨a,b,ab,sep⟩ := irr
    exact ⟨(a,b),(a,b),diag a b ab,sep⟩
  refine ⟨R,?_,?_,?_,fun x y h => ⟨(x,y),diag x y ((star_strict irr).contains x y h)⟩,
    fun x y h => ⟨(x,y),diag x y ((star_strict irr).contains x y h)⟩,
    strict,strictR,?_⟩
  · intro s x y h
    choose t l r using fun i => (h i).1
    exact ⟨⟨(M.prod M).op s t,F.closed s x t l,F.closed s y t r⟩,
      F.closed s (fun i => ((x i).1,(x i).1)) (fun i => ((y i).1,(y i).1)) (fun i => (h i).2.1),
      (star_strict irr).closed s _ _ (fun i => (h i).2.2)⟩
  · rintro x x' y h ⟨⟨t,l,r⟩,d,st⟩
    exact ⟨⟨t,F.stableL h l,r⟩,F.stableL (x := (x.1,x.1)) ⟨h.1,h.1⟩ d,st⟩
  · rintro x y y' h ⟨⟨t,l,r⟩,d,st⟩
    exact ⟨⟨t,l,F.stableL h r⟩,F.stableR (y := (y.1,y.1)) ⟨h.1,h.1⟩ d,(star_strict irr).stable h.1 h.2 st⟩
  · rintro x y ⟨⟨t,l,r⟩,_,_⟩
    exact (F.detects l).trans (F.detects r).symm

theorem anchor_diagonal (F : Bridge θ θ) (rf : ReflexiveBridge F) (irr : IrreducibleCongruence θ) (a b : A) :
    (F.anchorBridge rf irr).rel (a,a) (b,b) ↔ F.rel (a,a) (b,b) :=
  ⟨fun h => h.2.1,fun h => ⟨⟨(b,b),h,rf b⟩,h,(star_strict irr).contains b b (θ.refl b)⟩⟩

theorem anchor_identical (F : Bridge θ θ) (rf : ReflexiveBridge F) (irr : IrreducibleCongruence θ)
    {a b : A} (h : congruenceStar θ a b) : (F.anchorBridge rf irr).rel (a,b) (a,b) := by
  obtain ⟨t,ht⟩ := h _ F.left_extension
  exact ⟨⟨t,ht,ht⟩,rf a,h⟩

theorem exists_optimal_anchor [Fintype A] (irr : IrreducibleCongruence θ) :
    ∃ G : Bridge θ θ, (∀ a b, G.rel (a,a) (b,b) ↔ optimalDiagonal θ a b) ∧
      (∀ {x y}, G.rel x y → optimalDiagonal θ x.1 y.1 ∧ congruenceStar θ y.1 y.2) ∧
      ∀ a b, congruenceStar θ a b → G.rel (a,b) (a,b) := by
  obtain ⟨F,rf,opt⟩ := exists_optimal_bridge irr
  exact ⟨F.anchorBridge rf irr,fun a b => (F.anchor_diagonal rf irr a b).trans (opt a b),
    fun h => ⟨(opt _ _).mp h.2.1,h.2.2⟩,fun _ _ => F.anchor_identical rf irr⟩

end ZhukCSP.Bridge
