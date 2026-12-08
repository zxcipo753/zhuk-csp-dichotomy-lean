import ZhukCSP.RectangularCoordinates
import ZhukCSP.PrimeFibers

namespace ZhukCSP

/-- The conclusion of Zhuk 8.17.1, with all compatibility and projection data. -/
structure PrimeBridgeLabel {w : Op A m} (θ : Congruence (singleAlg w)) (p : Nat) where
  rel : A → A → ZMod p → Prop
  closed : ∀ x y z, (∀ i, rel (x i) (y i) (z i)) → rel (w x) (w y) (sumOp m z)
  projection : ∀ a b, (∃ z, rel a b z) ↔ congruenceStar θ a b
  detects : ∀ {a b z}, rel a b z → (θ.r a b ↔ z = 0)

theorem PrimeBridgeLabel.zero_fiber {w : Op A m} {θ : Congruence (singleAlg w)} {p : Nat}
    (L : PrimeBridgeLabel θ p) (a b : A) : L.rel a b 0 ↔ θ.r a b := by
  refine ⟨fun h => (L.detects h).mpr rfl,fun h => ?_⟩
  obtain ⟨z,hz⟩ := (L.projection a b).mpr (fun Q hQ => hQ.contains a b h)
  exact (L.detects hz).mp h ▸ hz

/-- A split occurrence has an independent replacement value. Projecting that
value away describes the relaxed constraint. Setting the label to zero
recovers precisely the original constraint. -/
def SplitWitness {w : Op A m} {θ : Congruence (singleAlg w)} {p : Nat}
    (L : PrimeBridgeLabel θ p) (external : Set X) (first : X → A) (tail : X → B)
    (R : A → B → Prop) (x : X) (z : ZMod p) :=
  x ∈ external ∧ ∃ a, R a (tail x) ∧ L.rel (first x) a z

theorem split_zero_iff {w : Op A m} {v : Op B m} {R : A → B → Prop}
    (cl : Compatible (singleAlg w) (singleAlg v) R) (onto : ∀ a, ∃ b, R a b)
    (rect : RectangularAt R) (L : PrimeBridgeLabel (rectangularCongruence cl onto rect) p)
    (external : Set X) (first : X → A) (tail : X → B) (x : X) :
    SplitWitness L external first tail R x 0 ↔ x ∈ external ∧ R (first x) (tail x) := by
  constructor
  · rintro ⟨h,a,hr,hz⟩
    obtain ⟨b,hx,ha⟩ := (L.zero_fiber _ _).mp hz
    exact ⟨h,rect hx ha hr⟩
  · rintro ⟨h,hr⟩
    exact ⟨h,first x,hr,(L.zero_fiber _ _).mpr (⟨tail x,hr,hr⟩)⟩

theorem split_projection_iff {w : Op A m} {θ : Congruence (singleAlg w)}
    (L : PrimeBridgeLabel θ p) (external : Set X) (first : X → A) (tail : X → B)
    (R : A → B → Prop) (x : X) : (∃ z, SplitWitness L external first tail R x z) ↔
      x ∈ external ∧ ∃ a, congruenceStar θ (first x) a ∧ R a (tail x) := by
  constructor
  · rintro ⟨z,h,a,hr,hz⟩; exact ⟨h,a,(L.projection _ _).mp ⟨z,hz⟩,hr⟩
  · rintro ⟨h,a,ha,hr⟩; obtain ⟨z,hz⟩ := (L.projection _ _).mpr ha
    exact ⟨z,h,a,hr,hz⟩

/-- The prime-label step of 9.7 for arbitrary absorbing coordinate reductions.
The old assignment and the reduced assignment for the weakened constraint
are independent. No old assignment is required to hit a reduced coordinate. -/
theorem safe_restriction_prime_bridge [Fintype I] {D : I → Type} (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {u : Op X (m+2)}
    {w : Op A (m+2)} {v : Op B (m+2)} {R : A → B → Prop}
    (cl : Compatible (singleAlg w) (singleAlg v) R) (onto : ∀ a, ∃ b, R a b)
    (rect : RectangularAt R) (L : PrimeBridgeLabel (rectangularCongruence cl onto rect) p)
    {external : Set X} (ec : IsSubuniverse (singleAlg u) external)
    {first : X → A} {tail : X → B}
    (hf : AlgHom (singleAlg u) (singleAlg w) first) (ht : AlgHom (singleAlg u) (singleAlg v) tail)
    {vop : ∀ i, Op (D i) (m+2)} {f : ∀ i, X → D i}
    (hh : ∀ i, AlgHom (singleAlg u) (singleAlg (vop i)) (f i))
    {U : ∀ i, Set (D i)} (abs : ∀ i, Absorbing (singleAlg (vop i)) (U i) Set.univ)
    (old : ∃ x ∈ external, R (first x) (tail x))
    (weak : ∃ x ∈ external, (∃ a, congruenceStar (rectangularCongruence cl onto rect) (first x) a ∧
      R a (tail x)) ∧ ∀ i, f i x ∈ U i) :
    ∃ x ∈ external, R (first x) (tail x) ∧ ∀ i, f i x ∈ U i := by
  let P := SplitWitness L external first tail R
  let W := {q : X × ZMod p // P q.1 q.2}
  let alg : Alg (oneOpSig (m+2)) W := ⟨fun s x => by
    let xs := fun i => (x i).val.1
    let zs := fun i => (x i).val.2
    refine ⟨(u xs,sumOp (m+2) zs),ec s xs (fun i => (x i).property.1),?_⟩
    choose a ha hz using fun i => (x i).property.2
    refine ⟨w a,?_,?_⟩
    · rw [show tail (u xs) = v (tail ∘ xs) from ht s xs]; exact cl s a _ ha
    · rw [show first (u xs) = w (first ∘ xs) from hf s xs]; exact L.closed _ _ _ hz⟩
  have old0 : ∃ t : W, t.val.2 = 0 := by
    obtain ⟨x,hx,hr⟩ := old
    exact ⟨⟨(x,0),(split_zero_iff cl onto rect L external first tail x).mpr ⟨hx,hr⟩⟩,rfl⟩
  have reduced : ∃ t : W, ∀ i, f i t.val.1 ∈ U i := by
    obtain ⟨x,hx,hw,hu⟩ := weak
    obtain ⟨z,hz⟩ := (split_projection_iff L external first tail R x).mpr ⟨hx,hw⟩
    exact ⟨⟨(x,z),hz⟩,hu⟩
  obtain ⟨t,h0,hU⟩ := prime_zero_lifts_absorbing_box (M := alg) p m hi
    (f := fun i (q : W) => f i q.val.1) (fun i s x => hh i s _) abs
    (label := fun q : W => q.val.2) (fun _ _ => rfl) old0 reduced
  have hz : P t.val.1 0 := h0 ▸ t.property
  have h := (split_zero_iff cl onto rect L external first tail t.val.1).mp hz
  exact ⟨t.val.1,h.1,h.2,hU⟩

/-- Both nonlinear types in the absorbing/central assertion of 9.7 supply the
absorption needed by the prime-label argument. -/
theorem absorbing_of_binary_or_central [Finite A] {w : Op A m} {U : Set A}
    (h : BinaryAbsorbs (singleAlg w) U ∨ IsCentral w U) : Absorbing (singleAlg w) U Set.univ :=
  h.elim (fun hb => ⟨2,hb⟩) central_absorbing

end ZhukCSP
