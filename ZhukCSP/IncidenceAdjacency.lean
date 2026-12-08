import ZhukCSP.OptimalBridges
import ZhukCSP.ThreeCopy

namespace ZhukCSP

/-- Zhuk 8.19. Two incidence congruences which agree inside a third
congruence are adjacent if this agreement omits a pair of the third one. -/
theorem adjacent_of_equal_intersection {M : Alg S A} (σ θ φ : Congruence M)
    (agree : ∀ a b, σ.r a b → (θ.r a b ↔ φ.r a b)) (diff : ∃ a b, σ.r a b ∧ ¬ θ.r a b) :
    AdjacentCongruences θ φ := by
  let R (x y : A × A) := ∃ p q, θ.r x.1 p ∧ θ.r x.2 q ∧ φ.r p y.1 ∧ φ.r q y.2 ∧ σ.r p q
  have diag (a) : R (a,a) (a,a) := ⟨a,a,θ.refl _,θ.refl _,φ.refl _,φ.refl _,σ.refl _⟩
  have detect {x y : A × A} (h : R x y) : θ.r x.1 x.2 ↔ φ.r y.1 y.2 := by
    obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := h
    exact ⟨fun e => φ.trans (φ.symm h3) (φ.trans ((agree _ _ h5).mp (θ.trans (θ.symm h1) (θ.trans e h2))) h4),
      fun e => θ.trans h1 (θ.trans ((agree _ _ h5).mpr (φ.trans h3 (φ.trans e (φ.symm h4)))) (θ.symm h2))⟩
  obtain ⟨a,b,hs,apart⟩ := diff
  have off : R (a,b) (a,b) := ⟨a,b,θ.refl _,θ.refl _,φ.refl _,φ.refl _,hs⟩
  let F : Bridge θ φ := {
    rel := R
    closed := by
      intro s x y h; choose p q h1 h2 h3 h4 h5 using h
      exact ⟨M.op s p,M.op s q,θ.compat s _ _ h1,θ.compat s _ _ h2,
        φ.compat s _ _ h3,φ.compat s _ _ h4,σ.compat s _ _ h5⟩
    stableL := by
      rintro _ _ _ e ⟨p,q,h1,h2,h3,h4,h5⟩
      exact ⟨p,q,θ.trans (θ.symm e.1) h1,θ.trans (θ.symm e.2) h2,h3,h4,h5⟩
    stableR := by
      rintro _ _ _ e ⟨p,q,h1,h2,h3,h4,h5⟩
      exact ⟨p,q,h1,h2,φ.trans h3 e.1,φ.trans h4 e.2,h5⟩
    left_dom := fun a b h => ⟨(a,a),a,a,θ.refl _,θ.symm h,φ.refl _,φ.refl _,σ.refl _⟩
    right_dom := fun a b h => ⟨(a,a),a,a,θ.refl _,θ.refl _,φ.refl _,h,σ.refl _⟩
    strictL := ⟨_,_,off,apart⟩
    strictR := ⟨_,_,off,fun e => apart ((detect off).mpr e)⟩
    detects := fun h => detect h }
  exact ⟨F,diag⟩

def infCongruence {M : Alg S A} (θ φ : Congruence M) : Congruence M where
  toSetoid := θ.toSetoid ⊓ φ.toSetoid
  compat s x y h := ⟨θ.compat s x y (fun i => (h i).1),φ.compat s x y (fun i => (h i).2)⟩

/-- The last contradiction of 9.11, including the linear branch where the
third congruence is intersected with the kernel of all prime-sum factors. -/
theorem nonadjacent_split_obstruction {M : Alg S A} {θ φ : Congruence M} (σ : Congruence M)
    (notAdj : ¬ AdjacentCongruences θ φ) (left : ∀ a b, φ.r a b → σ.r a b → θ.r a b)
    (right : ∀ a b, θ.r a b → σ.r a b → φ.r a b) {a b} (h : σ.r a b) : θ.r a b := by
  by_contra miss
  exact notAdj (adjacent_of_equal_intersection σ θ φ
    (fun x y e => ⟨fun h => right x y h e,fun h => left x y h e⟩) ⟨a,b,h,miss⟩)

theorem nonadjacent_linear_split {w : Op A m} {θ φ : Congruence (singleAlg w)}
    (σ : Congruence (singleAlg w)) (notAdj : ¬ AdjacentCongruences θ φ)
    (left : ∀ a b, φ.r a b → σ.r a b → (primeKernel w).r a b → θ.r a b)
    (right : ∀ a b, θ.r a b → σ.r a b → (primeKernel w).r a b → φ.r a b)
    {a b} (h : σ.r a b) (linear : (primeKernel w).r a b) : θ.r a b :=
  nonadjacent_split_obstruction (infCongruence σ (primeKernel w)) notAdj
    (fun x y h e => left x y h e.1 e.2) (fun x y h e => right x y h e.1 e.2) ⟨h,linear⟩

end ZhukCSP
