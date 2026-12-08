import ZhukCSP.Affine
import ZhukCSP.Central

namespace ZhukCSP

/-- Intersect the inverse images of absorbing coordinates in the algebra of
witnesses. Different coordinates may use different absorption terms. -/
theorem absorbing_coordinate_box [Fintype I] {A : I → Type} {M : Alg S X}
    {N : ∀ i, Alg S (A i)} {f : ∀ i, X → A i} (hf : ∀ i, AlgHom M (N i) (f i))
    {U : ∀ i, Set (A i)} (abs : ∀ i, Absorbing (N i) (U i) Set.univ) :
    Absorbing M {x | ∀ i, f i x ∈ U i} Set.univ := by
  classical
  let box (F : Finset I) : Set X := {x | ∀ i ∈ F, f i x ∈ U i}
  have aux (F : Finset I) : Absorbing M (box F) Set.univ := by
    induction F using Finset.induction_on with
    | empty =>
      have e : box ∅ = Set.univ := by ext; simp [box]
      rw [e]
      exact ⟨1,by decide,Set.Subset.rfl,fun _ _ _ => trivial,fun _ _ _ => trivial,
        Term.var 0,fun _ _ _ _ => trivial⟩
    | insert i F _ ih =>
      obtain ⟨k,hk⟩ := abs i
      have e : box (insert i F) = f i ⁻¹' U i ∩ box F := by ext; simp [box]
      rw [e]; exact absorbing_inter ⟨k,preimage_absorbs (hf i) hk⟩ ih
  simpa [box] using aux Finset.univ

/-- A subuniverse of the prime sum algebra containing zero and a nonzero
element is the whole field. The ternary heap minor supplies the additive coset. -/
theorem prime_sum_subuniverse_full (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {D : Set (ZMod p)}
    (cl : IsSubuniverse (singleAlg (sumOp (m+2))) D) (zero : 0 ∈ D)
    {d : ZMod p} (hd : d ∈ D) (hne : d ≠ 0) : D = Set.univ := by
  have hc : HeapClosed D := by
    intro a ha b hb c hC
    rw [← sum_heap_minor m hi]
    exact cl () _ (Fin.forall_fin_succ.mpr ⟨ha,Fin.forall_fin_succ.mpr ⟨hC,fun _ => hb⟩⟩)
  obtain ⟨L,hL⟩ := prime_module_coset p hc zero
  have mem : d ∈ L := by simpa using (hL d).mp hd
  apply Set.eq_univ_iff_forall.mpr; intro x
  apply (hL x).mpr
  simpa [smul_eq_mul,div_mul_cancel₀ x hne] using L.smul_mem (x / d) mem

/-- Intersecting any finite family of absorbing coordinate conditions leaves
every previously attainable prime label attainable once the intersection is
nonempty. No projection onto any original coordinate is assumed surjective. -/
theorem prime_zero_lifts_absorbing_box [Fintype I] {A : I → Type} (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {M : Alg (oneOpSig (m+2)) X}
    {N : ∀ i, Alg (oneOpSig (m+2)) (A i)} {f : ∀ i, X → A i}
    (hf : ∀ i, AlgHom M (N i) (f i)) {U : ∀ i, Set (A i)}
    (abs : ∀ i, Absorbing (N i) (U i) Set.univ)
    {label : X → ZMod p} (hom : AlgHom M (singleAlg (sumOp (m+2))) label)
    (zero : ∃ x, label x = 0) (hit : ∃ x, ∀ i, f i x ∈ U i) :
    ∃ x, label x = 0 ∧ ∀ i, f i x ∈ U i := by
  classical
  obtain ⟨a,ha⟩ := hit
  by_cases h : label a = 0
  · exact ⟨a,h,ha⟩
  have cl : IsSubuniverse (singleAlg (sumOp (m+2))) (Set.range label) := by
    intro s x hx; choose y hy using hx
    exact ⟨M.op s y,(hom s y).trans (congrArg _ (funext hy))⟩
  have onto := Set.range_eq_univ.mp (prime_sum_subuniverse_full p m hi cl zero ⟨a,rfl⟩ h)
  obtain ⟨k,hk⟩ := absorbing_coordinate_box hf abs
  let B : Set X := {x | ∀ i, f i x ∈ U i}
  have eqn : label '' B = Set.univ := prime_sum_absorber_full p (m+2) hi
    ⟨k,image_absorbs hom onto hk⟩ ⟨_,a,ha,rfl⟩
  obtain ⟨x,hx,h0⟩ := (show (0 : ZMod p) ∈ label '' B from eqn.symm ▸ Set.mem_univ _)
  exact ⟨x,h0,hx⟩

end ZhukCSP
