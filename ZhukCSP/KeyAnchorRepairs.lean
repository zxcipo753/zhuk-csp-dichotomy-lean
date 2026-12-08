import ZhukCSP.ConstraintBridges
import ZhukCSP.KeyTupleCovers
import ZhukCSP.OptimalBridges

namespace ZhukCSP

/-- An essential occurrence repairs a key tuple at that same occurrence.
The two unary-vector images agree on every unchanged coordinate. -/
theorem KeyTuple.repairs_at {I : Type} {A : I → Type} {R : Set ((i : I) → A i)}
    {key} (hk : KeyTuple R key) (i : I) {x y} (hx : x ∈ R) (miss : y ∉ R)
    (same : ∀ j, j ≠ i → x j = y j) : ∃ z ∈ R, ∀ j, j ≠ i → z j = key j := by
  obtain ⟨f,pres,map⟩ := hk.2 y miss
  exact ⟨fun j => f j (x j),pres x hx,fun j ne => (congrArg (f j) (same j ne)).trans (map j)⟩

/-- An omitted pair in the least strict extension determines the whole
incidence kernel. Compatibility is needed on the parent relation and
stability under the proposed congruence on the distinguished coordinate. -/
theorem kernel_of_omitted_star {M : Alg S A} {N : Alg S B} {θ : Congruence M} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (stable : ∀ {a b t}, θ.r a b → R a t → R b t)
    {a b} (star : congruenceStar θ a b) (miss : ¬ Shared R a b) : CoordinateKernel θ R := by
  have sub (x y) (xy : θ.r x y) : Shared R x y := by
    obtain ⟨c,xc⟩ := onto x; exact ⟨c,xc,stable xy xc⟩
  refine ⟨fun x y => ⟨sub x y,fun common => ?_⟩,stable⟩
  by_contra ne
  have ext : StrictExtension θ (Shared R) := {
    closed := by
      intro s l r h; choose t ll rr using h
      exact ⟨N.op s t,cl s l t ll,cl s r t rr⟩
    stable := by rintro _ _ _ _ left right ⟨z,l,r⟩; exact ⟨z,stable left l,stable right r⟩
    contains := sub
    strict := ⟨x,y,common,ne⟩ }
  exact miss (star _ ext)

/-- When reduced shared tails are rectangular and the incidence trace has
been established, a rejected single-coordinate change omits its star pair
already in the parent. The tail domains and their projections may differ. -/
theorem kernel_of_reduced_star {M : Alg S A} {N : Alg S B} {θ : Congruence M} {R : A → B → Prop}
    (cl : Compatible M N R) (onto : ∀ a, ∃ b, R a b) (stable : ∀ {a b t}, θ.r a b → R a t → R b t)
    {U : A → C → Prop} (rect : RectangularAt U) {a b c} (yes : U a c) (no : ¬ U b c)
    (star : congruenceStar θ a b) (trace : Shared R a b → Shared U a b) : CoordinateKernel θ R := by
  apply kernel_of_omitted_star cl onto stable star
  intro h
  obtain ⟨z,az,bz⟩ := trace h
  exact no (rect bz az yes)

/-- The last composition in 9.13 is reflexive at every value if both
diagonals cover opposite orientations of the same subdirect projection. -/
theorem adjacent_of_return_bridges {M : Alg S A} {N : Alg S B}
    {θ σ : Congruence M} {φ : Congruence N} (irr : IrreducibleCongruence φ)
    (out : Bridge θ φ) (back : Bridge φ σ) {R : A → B → Prop}
    (total : ∀ a, ∃ b, R a b) (forward : ∀ a b, R a b → out.rel (a,a) (b,b))
    (reverse : ∀ a b, R a b → back.rel (b,b) (a,a)) : AdjacentCongruences θ σ := by
  refine ⟨out.comp back irr,fun a => ?_⟩
  obtain ⟨b,h⟩ := total a
  exact (out.comp_diagonal back irr a a).mpr ⟨b,forward a b h,reverse a b h⟩

end ZhukCSP
