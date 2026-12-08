import ZhukCSP.ReversedDifferenceBridge

namespace ZhukCSP.Simplified

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {R : A → A → B → B → Prop}

/-- In affine charts, the heap is a polynomial operation. Full diagonal
rows supply its parameters in any compatible bridge. -/
def HeapClosedBridgeRows (R : A → A → B → B → Prop) :=
  ∀ {a b c d e f g h i j k l}, R a b c d → R e f g h → R i j k l →
    R (a-e+i) (b-f+j) (c-g+k) (d-h+l)

theorem bridge_difference_origin (heap : HeapClosedBridgeRows R) (zeroRows : ∀ a c, R a a c c)
    (a b : A) (c d : B) : R a b c d ↔ R (a-b) 0 (c-d) 0 := by
  constructor
  · intro h; simpa using heap h (zeroRows b d) (zeroRows 0 0)
  · intro h; simpa using heap h (zeroRows 0 0) (zeroRows b d)

/-- Full pair projections and equality detection determine a unique map on
differences. It is an additive isomorphism, with no choice of orientation
imposed by symmetry alone. -/
theorem affine_bridge_difference_equiv (heap : HeapClosedBridgeRows R) (zeroRows : ∀ a c, R a a c c)
    (left : ∀ a b, ∃ c d, R a b c d) (right : ∀ c d, ∃ a b, R a b c d)
    (detect : ∀ {a b c d}, R a b c d → (a=b ↔ c=d)) :
    ∃ e : A ≃+ B, ∀ a b c d, R a b c d ↔ e (a-b) = c-d := by
  classical
  have exist (x : A) : ∃ y, R x 0 y 0 := by
    obtain ⟨c,d,h⟩ := left x 0
    exact ⟨c-d,by simpa using (bridge_difference_origin heap zeroRows ..).mp h⟩
  choose f hf using exist
  have unique {x y z} (h : R x 0 y 0) (k : R x 0 z 0) : y=z := by
    have r : R 0 0 (y-z) 0 := by simpa using heap h k (zeroRows 0 0)
    exact sub_eq_zero.mp ((detect r).mp rfl)
  let g : A →+ B := {
    toFun := f
    map_zero' := (detect (hf 0)).mp rfl
    map_add' := fun a b => unique (hf (a+b)) (by simpa using heap (hf a) (zeroRows 0 0) (hf b)) }
  have inj : Function.Injective g := by
    intro x y eqn
    have r : R (x-y) 0 (f x-f y) 0 := by simpa using heap (hf x) (hf y) (zeroRows 0 0)
    exact sub_eq_zero.mp ((detect r).mpr (sub_eq_zero.mpr eqn))
  have onto : Function.Surjective g := by
    intro y; obtain ⟨a,b,h⟩ := right y 0
    exact ⟨a-b,unique (hf _) (by simpa using (bridge_difference_origin heap zeroRows ..).mp h)⟩
  refine ⟨AddEquiv.ofBijective g ⟨inj,onto⟩,fun a b c d => ?_⟩
  rw [bridge_difference_origin heap zeroRows]
  change R (a-b) 0 (c-d) 0 ↔ f (a-b) = c-d
  exact ⟨unique (hf _),fun e => (congrArg (fun z => R (a-b) 0 z 0) e).mp (hf _)⟩

/-- On a symmetric self-bridge the map on differences is an involution. -/
theorem symmetric_bridge_difference_involutive {S : A → A → A → A → Prop} (e : A ≃+ A)
    (law : ∀ a b c d, S a b c d ↔ e (a-b) = c-d) (sym : ∀ a b c d, S a b c d → S c d a b) :
    Function.Involutive e := by
  intro a
  have h : S a 0 (e a) 0 := (law ..).mpr (by simp)
  simpa using (law ..).mp (sym _ _ _ _ h)

/-- Squaring with the converse removes the difference isomorphism. This
normalization works between two different affine carriers as well. -/
theorem affine_bridge_square_difference (e : A ≃+ B)
    (law : ∀ a b c d, R a b c d ↔ e (a-b) = c-d) (a b c d : A) :
    (∃ x y, R a b x y ∧ R c d x y) ↔ a-b = c-d := by
  refine ⟨fun ⟨x,y,r,s⟩ => e.injective (((law ..).mp r).trans ((law ..).mp s).symm),fun h => ?_⟩
  exact ⟨e (a-b),0,(law ..).mpr (by simp),(law ..).mpr (by simp [h])⟩

end ZhukCSP.Simplified

