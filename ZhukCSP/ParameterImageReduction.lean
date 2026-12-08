import ZhukCSP.TranslatedParameterFibres

namespace ZhukCSP.Simplified

/-- Any homomorphism between the two sum operations is a translate of an
additive map, even if the sum operation is not idempotent on parameters. -/
theorem sum_hom_additive_translation {G H : Type} [AddCommGroup G] [AddCommGroup H] {φ : G → H}
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (K := H) (m+2))) φ) :
    ∃ f : G →+ H, ∀ g, φ g = φ 0 + f g := by
  let c := ∑ _j : Fin m, φ 0
  have pair (a b : G) : φ (a+b) = φ a + (φ b + c) := by
    let rest : Fin (m+1) → G := Fin.cons b (fun _ : Fin m => 0)
    let z : Fin (m+2) → G := Fin.cons a rest
    have e := hom () z
    change φ (∑ i, z i) = ∑ i, φ (z i) at e
    simpa only [z,rest,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_const_zero,add_zero,c] using e
  have neg : φ 0 + c = 0 := by
    apply add_left_cancel (a := φ 0)
    simpa only [zero_add,add_zero] using (pair 0 0).symm
  have val : c = -(φ 0) := by rw [← zero_add c,← neg_add_cancel (φ 0),add_assoc,neg,add_zero]
  let f : G →+ H := {
    toFun x := φ x - φ 0
    map_zero' := sub_self _
    map_add' a b := by rw [pair,val]; abel }
  exact ⟨f,fun x => by change φ x = φ 0 + (φ x - φ 0); abel⟩

/-- Pass to the translated image, on which the sum operation is idempotent.
Every prime hyperplane in that image pulls back to a surjective prime
hyperplane on the full parameter group. -/
theorem classify_on_parameter_image {G H : Type} [AddCommGroup G] [AddCommGroup H] (B : Set H)
    {φ : G → H} (target : Idempotent (sumOp (K := H) (m+2)))
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (K := H) (m+2))) φ)
    (classify : ∀ (K : AddSubgroup H) (ψ : K → H), Idempotent (sumOp (K := K) (m+2)) →
      AlgHom (singleAlg (sumOp (K := K) (m+2))) (singleAlg (sumOp (K := H) (m+2))) ψ →
      (∀ k, ∃ g, ψ k = φ g) →
      ψ ⁻¹' B = ∅ ∨ ψ ⁻¹' B = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (l : K →+ ZMod p) (b : ZMod p),
        Function.Surjective l ∧ ψ ⁻¹' B = {k | l k = b}) :
    φ ⁻¹' B = ∅ ∨ φ ⁻¹' B = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (l : G →+ ZMod p) (b : ZMod p),
      Function.Surjective l ∧ φ ⁻¹' B = {g | l g = b} := by
  obtain ⟨f,aff⟩ := sum_hom_additive_translation hom
  let K := f.range
  let ψ (k : K) := φ 0 + k.val
  have hi : Idempotent (sumOp (K := K) (m+2)) := fun x => Subtype.ext
    ((map_sum K.subtype (fun _ : Fin (m+2) => x) Finset.univ).trans (target x.val))
  have hm : AlgHom (singleAlg (sumOp (K := K) (m+2))) (singleAlg (sumOp (K := H) (m+2))) ψ := by
    rintro ⟨⟩ x
    change φ 0 + K.subtype (∑ j, x j) = ∑ j, (φ 0 + (x j).val)
    rw [map_sum,Finset.sum_add_distrib]
    exact congrArg (· + ∑ j, (x j).val) (target (φ 0)).symm
  have onto : Function.Surjective f.rangeRestrict := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  have same : φ ⁻¹' B = f.rangeRestrict ⁻¹' (ψ ⁻¹' B) := Set.ext (fun x => (congrArg (· ∈ B) (aff x)).to_iff)
  rw [same]
  rcases classify K ψ hi hm (fun ⟨_,x,e⟩ => ⟨x,e ▸ (aff x).symm⟩) with h | h | ⟨p,hp,l,b,sur,h⟩
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (Or.inl (by rw [h]; rfl))
  · exact Or.inr (Or.inr ⟨p,hp,l.comp f.rangeRestrict,b,sur.comp onto,by rw [h]; rfl⟩)

end ZhukCSP.Simplified
