import ZhukCSP.Bridges

namespace ZhukCSP

/-- The congruence of an actual rectangular coordinate tracks precisely which
coordinate values can occur with the same assignment to all other positions. -/
structure CoordinateKernel {M : Alg S A} (θ : Congruence M) (R : A → B → Prop) : Prop where
  common : ∀ a b, θ.r a b ↔ Shared R a b
  stable : ∀ {a b y}, θ.r a b → R a y → R b y

theorem kernel_of_rectangular {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (rect : RectangularAt R) :
    CoordinateKernel (rectangularCongruence cl onto rect) R where
  common _ _ := Iff.rfl
  stable := by rintro _ _ _ ⟨t,ha,hb⟩ h; exact rect hb ha h

/-- Zhuk 8.20. Two parallel rows supply a bridge between their endpoint
coordinates. The diagonal of the bridge is exactly the binary projection. -/
theorem bridge_of_rectangular_corner {M : Alg S A} {N : Alg S B} {K : Alg S C}
    {T : A → C → B → Prop} (cl : ∀ s x y z, (∀ i, T (x i) (y i) (z i)) →
      T (M.op s x) (K.op s y) (N.op s z))
    {θ : Congruence M} {φ : Congruence N}
    (left : CoordinateKernel θ (fun a (t : C × B) => T a t.1 t.2))
    (right : CoordinateKernel φ (fun b (t : A × C) => T t.1 t.2 b))
    (ontoL : ∀ a, ∃ z b, T a z b) (ontoR : ∀ b, ∃ a z, T a z b)
    (corner : ∃ a b z c d, T a z b ∧ T c z d ∧ ¬ T c z b) :
    ∃ F : Bridge θ φ, ∀ a b, F.rel (a,a) (b,b) ↔ ∃ z, T a z b := by
  let R (x : A × A) (y : B × B) := ∃ z, T x.1 z y.1 ∧ T x.2 z y.2
  have detect {x y} (h : R x y) : θ.r x.1 x.2 ↔ φ.r y.1 y.2 := by
    obtain ⟨z,ha,hb⟩ := h
    exact ⟨fun e => (right.common _ _).mpr ⟨(x.2,z),left.stable (y := (z,y.1)) e ha,hb⟩,
      fun e => (left.common _ _).mpr ⟨(z,y.2),right.stable (y := (x.1,z)) e ha,hb⟩⟩
  obtain ⟨a,b,z,c,d,h,g,missing⟩ := corner
  have ne : ¬ θ.r a c := fun e => missing (left.stable (y := (z,b)) e h)
  have pair : R (a,c) (b,d) := ⟨z,h,g⟩
  let F : Bridge θ φ := {
    rel := R
    closed := by
      intro s x y h; choose t ht hs using h
      exact ⟨K.op s t,cl s _ t _ ht,cl s _ t _ hs⟩
    stableL := by
      rintro x x' y ⟨e,g⟩ ⟨t,h1,h2⟩
      exact ⟨t,left.stable (y := (t,y.1)) e h1,left.stable (y := (t,y.2)) g h2⟩
    stableR := by
      rintro x y y' ⟨e,g⟩ ⟨t,h1,h2⟩
      exact ⟨t,right.stable (y := (x.1,t)) e h1,right.stable (y := (x.2,t)) g h2⟩
    left_dom := by
      intro x x' e; obtain ⟨t,y,h⟩ := ontoL x
      exact ⟨(y,y),t,h,left.stable (y := (t,y)) e h⟩
    right_dom := by
      intro y y' e; obtain ⟨x,t,h⟩ := ontoR y
      exact ⟨(x,x),t,h,right.stable (y := (x,t)) e h⟩
    strictL := ⟨(a,c),(b,d),pair,ne⟩
    strictR := ⟨(a,c),(b,d),pair,fun e => ne ((detect pair).mpr e)⟩
    detects := detect }
  exact ⟨F,fun _ _ => ⟨fun ⟨z,h,_⟩ => ⟨z,h⟩,fun ⟨z,h⟩ => ⟨z,h,h⟩⟩⟩

/-- The critical tuple extends after deleting either endpoint of an essential
scope. The two extensions furnish the corner required in 8.20 (Zhuk 8.21.1). -/
theorem critical_constraint_bridge {M : Alg S A} {N : Alg S B} {K : Alg S C}
    {T : A → C → B → Prop} (cl : ∀ s x y z, (∀ i, T (x i) (y i) (z i)) →
      T (M.op s x) (K.op s y) (N.op s z))
    {θ : Congruence M} {φ : Congruence N}
    (left : CoordinateKernel θ (fun a (t : C × B) => T a t.1 t.2))
    (right : CoordinateKernel φ (fun b (t : A × C) => T t.1 t.2 b))
    (ontoL : ∀ a, ∃ z b, T a z b) (ontoR : ∀ b, ∃ a z, T a z b)
    (prL : ∃ a a', ¬ θ.r a a') (prR : ∃ b b', ¬ φ.r b b')
    (crit : CriticalTuple M (K.prod N) (fun a t => T a t.1 t.2)) :
    ∃ F : Bridge θ φ, ∀ a b, F.rel (a,a) (b,b) ↔ ∃ z, T a z b := by
  apply bridge_of_rectangular_corner cl left right ontoL ontoR
  obtain ⟨c,⟨z,b⟩,miss,h⟩ := crit
  obtain ⟨a,ha⟩ := h (fun _ t => ∃ a, T a t.1 t.2) (by
    intro s x y h; choose a ha using h; exact ⟨M.op s a,cl s a _ _ ha⟩)
    (fun x _ h => ⟨x,h⟩) (by
      obtain ⟨x,y,ne⟩ := prL; obtain ⟨u,v,hv⟩ := ontoL y
      exact ⟨x,(u,v),⟨y,hv⟩,fun hx => ne ((left.common _ _).mpr ⟨(u,v),hx,hv⟩)⟩)
  obtain ⟨d,hd⟩ := h (fun x t => ∃ b, T x t.1 b) (by
    intro s x y h; choose b hb using h; exact ⟨N.op s b,cl s x _ b hb⟩)
    (fun _ t h => ⟨t.2,h⟩) (by
      obtain ⟨x,y,ne⟩ := prR; obtain ⟨u,v,hv⟩ := ontoR y
      exact ⟨u,(v,x),⟨y,hv⟩,fun hx => ne ((right.common _ _).mpr ⟨(u,v),hx,hv⟩)⟩)
  exact ⟨a,b,z,c,d,ha,hd,miss⟩

end ZhukCSP
