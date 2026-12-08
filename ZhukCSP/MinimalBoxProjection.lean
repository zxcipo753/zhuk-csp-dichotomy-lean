import ZhukCSP.LocalStrategyProjections

namespace ZhukCSP

/-- The inputs of a pp formula may have proper projections. For a binary,
central or linear box only the output projection needs to be onto. -/
theorem minimal_box_output {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    [Fintype X] [Fintype B] {u : Op X (m+2)} {v : Op B (m+2)} {w : (i : I) → Op (A i) (m+2)}
    (hu : SpecialWNU u) (hv : SpecialWNU v) (hw : ∀ i, SpecialWNU (w i)) {K : StrategyKind (m+2)}
    (npc : K ≠ .pc) (bf : K = .linear → BinaryFree (singleAlg v))
    {f : ∀ i, X → A i} (hf : ∀ i, AlgHom (singleAlg u) (singleAlg (w i)) (f i))
    {g : X → B} (hg : AlgHom (singleAlg u) (singleAlg v) g) (onto : Function.Surjective g)
    {C : (i : I) → Set (A i)} (typed : ∀ i, StrategyStage.DomainBlock K (w i) (C i))
    {D : Set B} (minimal : Minimal (fun U => U.Nonempty ∧ StrategyStage.DomainBlock K v U) D)
    (hit : ∃ x, ∀ i, f i x ∈ C i) (sub : ∀ x, (∀ i, f i x ∈ C i) → g x ∈ D) :
    ∀ b ∈ D, ∃ x, (∀ i, f i x ∈ C i) ∧ g x = b := by
  let U : Set X := {x | ∀ i, f i x ∈ C i}
  have ne : U.Nonempty := hit
  have block : StrategyStage.DomainBlock K v (g '' U) := by
    cases K with
    | binary t => exact binary_term_image hg onto (binary_term_box hf typed hit)
    | central =>
      obtain ⟨x,hx⟩ := hit
      have c := central_finite_inter hu (C := fun i => f i ⁻¹' C i)
        (fun i => central_preimage_meets hu (hf i) (typed i) ⟨x,hx i⟩) ⟨x,hx⟩
      exact central_image_onto hv hg onto c ne
    | linear => exact linear_box_projection (fun i => (hw i).1.2.1) typed hf (bf rfl) hg onto hit
    | pc => exact (npc rfl).elim
  exact fun _ h => minimal.2 ⟨ne.image g,block⟩ (fun _ ⟨x,hx,e⟩ => e ▸ sub x hx) h

/-- Lemma 8.3. A full boundary projection stays full inside an inhabited
minimal reduction. Earlier boundary values are fixed in the row relation
before applying the unary projection lemma to the next coordinate. -/
theorem zhuk_8_3 {I Q : Type} [Fintype I] [Fintype Q] {A : I → Type} [∀ i, Fintype (A i)]
    {w : (i : I) → Op (A i) (m+2)} (hw : ∀ i, SpecialWNU (w i))
    {R : Set ((i : I) → A i)} (closed : IsSubuniverse (singleAlg (piOp w)) R)
    (pos : Q → I) (full : ∀ a : (q : Q) → A (pos q), ∃ z ∈ R, ∀ q, z (pos q) = a q)
    {K : StrategyKind (m+2)} (npc : K ≠ .pc) (bf : K = .linear → ∀ q, BinaryFree (singleAlg (w (pos q))))
    {C : (i : I) → Set (A i)} (typed : ∀ i, StrategyStage.DomainBlock K (w i) (C i))
    (minimal : ∀ q, Minimal (fun U => U.Nonempty ∧ StrategyStage.DomainBlock K (w (pos q)) U) (C (pos q)))
    (hit : ∃ z ∈ R, ∀ i, z i ∈ C i) (a : (q : Q) → A (pos q)) (ha : ∀ q, a q ∈ C (pos q)) :
    ∃ z ∈ R, (∀ i, z i ∈ C i) ∧ ∀ q, z (pos q) = a q := by
  classical
  have extend (F : Finset Q) : ∃ z ∈ R, (∀ i, z i ∈ C i) ∧ ∀ q ∈ F, z (pos q) = a q := by
    induction F using Finset.induction_on with
    | empty => obtain ⟨z,h,mem⟩ := hit; exact ⟨z,h,mem,by simp⟩
    | insert q F fresh ih =>
      let : Nonempty I := ⟨pos q⟩
      let T := {z ∈ R | ∀ j ∈ F, z (pos j) = a j}
      have ct : IsSubuniverse (singleAlg (piOp w)) T := by
        intro s x hx
        exact ⟨closed s x (fun k => (hx k).1),fun j hj => (congrArg (w (pos j))
          (funext fun k => (hx k).2 j hj)).trans ((hw _).1.2.1 _)⟩
      let := Fintype.ofFinite T
      let eval (i : I) (z : T) := z.val i
      have hom (i) : AlgHom (singleAlg (subOp ct)) (singleAlg (w i)) (eval i) := fun _ _ => rfl
      have onto : Function.Surjective (eval (pos q)) := by
        intro b
        obtain ⟨z,hz,h⟩ := full (Function.update a q b)
        refine ⟨⟨z,hz,fun j hj => ?_⟩,?_⟩
        · have distinct : j ≠ q := fun e => fresh (e ▸ hj)
          simpa [Function.update_of_ne distinct] using h j
        · simpa [eval] using h q
      obtain ⟨z,hz,pins,agrees⟩ := ih
      obtain ⟨x,hx,ex⟩ := minimal_box_output (special_wnu_subOp (special_wnu_pi hw) ct)
        (hw _) hw npc (fun e => bf e q) hom (hom _) onto typed (minimal q)
        ⟨⟨z,hz,agrees⟩,pins⟩ (fun _ h => h _) _ (ha q)
      exact ⟨x.val,x.property.1,hx,fun j hj => (Finset.mem_insert.mp hj).elim
        (fun e => e ▸ ex) (x.property.2 j)⟩
  obtain ⟨z,h,mem,e⟩ := extend Finset.univ
  exact ⟨z,h,mem,fun q => e q (Finset.mem_univ _)⟩

end ZhukCSP
