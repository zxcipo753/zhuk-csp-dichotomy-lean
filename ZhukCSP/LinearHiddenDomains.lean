import ZhukCSP.MinimalLinearProjections
import ZhukCSP.AffineCornerCompletion
import ZhukCSP.CrucialSeparation

namespace ZhukCSP

/-- The hidden domains in 9.9, Case 2. After pinning the exposed positions,
take the actual projections of the resulting row relation. These are linear
subuniverses, and the exposed projections are exactly the prescribed classes. -/
theorem linear_hidden_domain_extension {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    {w : (i : I) → Op (A i) (m+2)} {R : Set ((i : I) → A i)}
    (cl : IsSubuniverse (singleAlg (piOp w)) R) (sd : CoordinateSubdirect R)
    (hi : ∀ i, Idempotent (w i)) (bf : ∀ i, BinaryFree (singleAlg (w i)))
    (O : Set I) (C : (j : O) → Set (A j.val))
    (minC : ∀ j, Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (w j.val) U) (C j))
    (hit : ∃ x ∈ R, ∀ j : O, x j.val ∈ C j) :
    ∃ B : (i : I) → Set (A i),
      (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (w i) (B i)) ∧ (∀ j : O, B j.val = C j) ∧
      (∀ x ∈ R, (∀ i, x i ∈ B i) ↔ ∀ j : O, x j.val ∈ C j) ∧
      ∀ i a, a ∈ B i ↔ ∃ x ∈ R, (∀ j, x j ∈ B j) ∧ x i = a := by
  classical
  let op : Op R (m+2) := subOp cl
  let ev (i) (x : R) := x.val i
  let U : Set R := {x | ∀ j : O, ev j.val x ∈ C j}
  let B (i) := ev i '' U
  have hom (i) : AlgHom (singleAlg op) (singleAlg (w i)) (ev i) := fun _ _ => rfl
  have onto (i) : Function.Surjective (ev i) := by
    intro a; obtain ⟨x,hx,e⟩ := sd i a; exact ⟨⟨x,hx⟩,e⟩
  obtain ⟨x,hx,px⟩ := hit
  have ne : U.Nonempty := ⟨⟨x,hx⟩,px⟩
  have typed (i) : (B i).Nonempty ∧ LinearStrategyBlock (w i) (B i) :=
    ⟨ne.image (ev i),linear_box_projection (fun j : O => hi j.val) (fun j => (minC j).1.2)
      (fun j => hom j.val) (bf i) (hom i) (onto i) ne⟩
  have eqn (j : O) : B j.val = C j := by
    have le : B j.val ⊆ C j := fun _ ⟨_,hz,e⟩ => e ▸ hz j
    exact Set.Subset.antisymm le ((minC j).2 (typed _) le)
  have exactBox (s : (i : I) → A i) (hs : s ∈ R) :
      (∀ i, s i ∈ B i) ↔ ∀ j : O, s j.val ∈ C j :=
    ⟨fun h j => eqn j ▸ h j.val,fun h i => ⟨⟨s,hs⟩,h,rfl⟩⟩
  refine ⟨B,typed,eqn,exactBox,fun i a => ?_⟩
  exact ⟨fun ⟨s,h,e⟩ => ⟨s.val,s.property,(exactBox _ s.property).mpr h,e⟩,
    fun ⟨s,hs,pins,e⟩ => e ▸ pins i⟩

/-- In particular, an old three-copy corner in the exposed prime classes
suffices to construct all the hidden domains when the three rows already
lie in the current stage. Every projection is witnessed by a single row
meeting the complete new box. -/
theorem linear_hidden_domains_of_corner {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    {w : (i : I) → Op (A i) (m+2)} {R : Set ((i : I) → A i)}
    (cl : IsSubuniverse (singleAlg (piOp w)) R) (sd : CoordinateSubdirect R)
    (hi : ∀ i, Idempotent (w i)) (bf : ∀ i, BinaryFree (singleAlg (w i)))
    (O : Set I) {a : (i : I) → A i} {cut : Set I} (corners : a ∈ cornerExtension cut R) :
    ∃ B : (i : I) → Set (A i), (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (w i) (B i)) ∧
      (∀ j : O, B j.val = {b | (primeKernel (w j.val)).r b (a j.val)}) ∧
      ∀ i b, b ∈ B i ↔ ∃ x ∈ R, (∀ j, x j ∈ B j) ∧ x i = b := by
  let C (j : O) := {b | (primeKernel (w j.val)).r b (a j.val)}
  have minC (j : O) : Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (w j.val) U) (C j) :=
    (minimal_linear_iff_class (hi _) _ ((primeKernel _).refl _)).mpr rfl
  obtain ⟨z,hz,e⟩ := cornerExtension_lifts_primeKernel hi cl corners
  obtain ⟨B,typed,exposed,_,proj⟩ := linear_hidden_domain_extension cl sd hi bf O C minC ⟨z,hz,fun j => e j.val⟩
  exact ⟨B,typed,exposed,proj⟩

end ZhukCSP
