import ZhukCSP.CentralImages
import ZhukCSP.PrimeFibers
import ZhukCSP.UniformStrongSteps

namespace ZhukCSP.Simplified

theorem central_box [Fintype I] {A : I → Type} {M : Alg S X} {N : ∀ i, Alg S (A i)}
    {f : ∀ i, X → A i} (h : ∀ i, AlgHom M (N i) (f i)) {B : ∀ i, Set (A i)}
    (c : ∀ i, Central (N i) (B i)) : Central M {x | ∀ i, f i x ∈ B i} := by
  classical
  let box (U : Finset I) : Set X := {x | ∀ i ∈ U, f i x ∈ B i}
  have claim (U : Finset I) : Central M (box U) := by
    induction U using Finset.induction_on with
    | empty => simpa [box] using central_universe M
    | insert i U _ ih =>
      have eqn : box (insert i U) = f i ⁻¹' B i ∩ box U := by ext; simp [box]
      exact eqn.symm ▸ central_intersection (central_preimage (h i) (c i)) ih
  simpa [box] using claim Finset.univ

/-- Lemma 19 for central subalgebras. The output sort is the image of
the original witness relation, so the output evaluation is onto. -/
theorem central_projection [Finite X] [Fintype I] {A : I → Type} {M : Alg S X}
    {N : ∀ i, Alg S (A i)} {O : Alg S Y} (idem : M.Idem)
    {f : ∀ i, X → A i} (h : ∀ i, AlgHom M (N i) (f i)) {B : ∀ i, Set (A i)}
    (c : ∀ i, Central (N i) (B i)) {g : X → Y} (hg : AlgHom M O g) (onto : Function.Surjective g) :
    Central O (g '' {x | ∀ i, f i x ∈ B i}) :=
  central_image hg onto idem (central_box h c)

/-- Binary version of Lemma 19 for a fixed common witnessing term. -/
theorem common_binary_projection {I : Type} {A : I → Type} {M : Alg S X} {O : Alg S Y} {N : ∀ i, Alg S (A i)}
    {f : ∀ i, X → A i} (h : ∀ i, AlgHom M (N i) (f i)) {B : ∀ i, Set (A i)} {t}
    (block : ∀ i, BinaryBlock (N i) t (B i) Set.univ)
    (live : ∃ x, ∀ i, f i x ∈ B i) {g : X → Y} (hg : AlgHom M O g) (onto : Function.Surjective g) :
    BinaryBlock O t (g '' {x | ∀ i, f i x ∈ B i}) Set.univ :=
  binary_term_image hg onto (binary_term_box h block live)

/-- With independent terms the image still absorbs, which suffices at the
prime-label projection in Theorem 41(2). -/
theorem absorbing_projection [Fintype I] {A : I → Type} {M : Alg S X} {O : Alg S Y} {N : ∀ i, Alg S (A i)}
    {f : ∀ i, X → A i} (h : ∀ i, AlgHom M (N i) (f i)) {B : ∀ i, Set (A i)}
    (ab : ∀ i, Absorbing (N i) (B i) Set.univ) {g : X → Y}
    (hg : AlgHom M O g) (onto : Function.Surjective g) :
    Absorbing O (g '' {x | ∀ i, f i x ∈ B i}) Set.univ := by
  obtain ⟨k,hk⟩ := absorbing_coordinate_box h ab
  exact ⟨k,image_absorbs hg onto hk⟩

/-- A nonempty binary absorber meets every nonempty geometric center. -/
theorem binary_meets_central [Finite A] {M : Alg S A} (hi : M.Idem) {B C : Set A}
    (ba : BinaryAbsorbs M B) (c : Central M C) (bLive : B.Nonempty) (cLive : C.Nonempty) :
    (B ∩ C).Nonempty := by
  classical
  by_contra empty
  obtain ⟨b,hb,avoid⟩ := cross_avoids_subalgebra hi c ba.2.2.1 bLive (fun a ha hc => empty ⟨a,ha,hc⟩)
  obtain ⟨u,hu⟩ := cLive
  obtain ⟨_,_,_,_,t,abs⟩ := ba
  let x : Fin 2 → A := ![b,u]
  let y : Fin 2 → A := ![u,b]
  have bx := abs x 1 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact hb | exact (ne rfl).elim)
  have by' := abs y 0 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact hb | exact (ne rfl).elim)
  apply avoid _ bx _ by'
  apply compatible_term (R := fun a d => (a,d) ∈ generated (M.prod M) (arms C b))
    (fun s a d h => generated_closed _ _ s (fun i => (a i,d i)) h) t
  intro i; fin_cases i
  · exact generated_contains _ _ (Or.inl ⟨rfl,hu⟩)
  · exact generated_contains _ _ (Or.inr ⟨hu,rfl⟩)

end ZhukCSP.Simplified
