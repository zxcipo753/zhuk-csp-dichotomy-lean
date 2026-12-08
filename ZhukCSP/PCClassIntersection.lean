import ZhukCSP.PCStrategyProjection

namespace ZhukCSP

theorem centerFree_image [Finite A] [Finite B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    (onto : Function.Surjective f) : CenterFree v := by
  intro C hc ⟨b,hb⟩
  obtain ⟨a,rfl⟩ := onto b
  have all := cf _ (central_preimage hw hf onto hc) ⟨a,hb⟩
  apply Set.eq_univ_iff_forall.mpr; intro b
  obtain ⟨s,rfl⟩ := onto b
  exact Set.eq_univ_iff_forall.mp all s

/-- The projection of a congruence class to an eligible PC quotient is
either constant or surjective when the source is center-free. -/
theorem pc_class_constant_or_onto [Fintype A] [Fintype B] [Nonempty B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    (onto : Function.Surjective f) (bf : BinaryFree (singleAlg v)) (pc : PolynomiallyComplete (singleAlg v))
    (θ : Congruence (singleAlg w)) (a : A) :
    (∀ x, θ.r x a → f x = f a) ∨ ∀ b, ∃ x, θ.r x a ∧ f x = b := by
  classical
  let q := Quotient.mk θ.toSetoid
  let := Fintype.ofFinite (Quotient θ.toSetoid)
  let u := θ.quotAlg.op ()
  have hq : AlgHom (singleAlg w) (singleAlg u) q := quotient_hom θ
  let R (d : Quotient θ.toSetoid) (b : B) := ∃ x, q x = d ∧ f x = b
  have hr : Compatible (singleAlg u) (singleAlg v) R := by
    intro s x y h; choose z h1 h2 using h
    exact ⟨w z,(hq s z).trans (congrArg u (funext h1)),(hf s z).trans (congrArg v (funext h2))⟩
  have sd : Subdirect R := ⟨fun d => by obtain ⟨x,rfl⟩ := Quotient.mk_surjective d; exact ⟨_,x,rfl,rfl⟩,
    fun b => by obtain ⟨x,rfl⟩ := onto b; exact ⟨_,x,rfl,rfl⟩⟩
  rcases pc_subdirect_function_or_full (special_wnu_image hw hq Quotient.mk_surjective)
    (special_wnu_image hw hf onto) (centerFree_image hw cf hq Quotient.mk_surjective) bf pc hr sd with h | h
  · exact Or.inl (fun x hx => (h (q a)).unique ⟨x,Quotient.sound hx,rfl⟩ ⟨a,rfl,rfl⟩)
  · exact Or.inr (fun b => by obtain ⟨x,hx,ex⟩ := h (q a) b; exact ⟨x,Quotient.exact hx,ex⟩)

/-- The nonempty trace of a PC block on a congruence class, in the actual
induced algebra. Constant quotient coordinates contribute the full carrier. -/
theorem pc_trace_on_class [Fintype A] [Finite X] {w : Op A m} {v : Op X m}
    (hw : SpecialWNU w) (cf : CenterFree w) {g : X → A} (hg : AlgHom (singleAlg v) (singleAlg w) g)
    (σ : Congruence (singleAlg w)) (a : A) (range : ∀ y, (∃ x, g x = y) ↔ σ.r y a)
    {C : Set A} (pc : PCSubuniverse w C) (hit : (g ⁻¹' C).Nonempty) : PCSubuniverse v (g ⁻¹' C) := by
  classical
  obtain ⟨n,θ,c,hθ,mem⟩ := pc
  obtain ⟨z,hz⟩ := hit
  have e : g ⁻¹' C = {x | ∀ i, (θ i).r (g x) (c i)} := Set.ext (fun x => mem (g x))
  rw [e]; apply pc_finite_inter (C := fun i => {x | (θ i).r (g x) (c i)}); intro i
  let f := Quotient.mk (θ i).toSetoid
  let := Fintype.ofFinite (Quotient (θ i).toSetoid)
  let : Nonempty (Quotient (θ i).toSetoid) := ⟨f a⟩
  let op := (θ i).quotAlg.op ()
  have hom : AlgHom (singleAlg w) (singleAlg op) f := quotient_hom _
  have eqn : {x | (θ i).r (g x) (c i)} = {x | (f ∘ g) x = f (c i)} :=
    Set.ext (fun _ => ⟨Quotient.sound,Quotient.exact⟩)
  rw [eqn]
  rcases pc_class_constant_or_onto hw cf hom Quotient.mk_surjective (hθ i).2.1 (hθ i).1 σ a with one | all
  · have const (x) := one (g x) ((range _).mp ⟨x,rfl⟩)
    have h : {x | (f ∘ g) x = f (c i)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr (fun x => (const x).trans ((const z).symm.trans (Quotient.sound ((mem _).mp hz i))))
    rw [h]; exact pc_univ v
  · apply pc_hom_fiber (special_wnu_image hw hom Quotient.mk_surjective)
      (fun s x => (congrArg f (hg s x)).trans (hom s _)) _ (hθ i).1 (hθ i).2.1 (hθ i).2.2
    intro b; obtain ⟨y,hy,e⟩ := all b; obtain ⟨x,rfl⟩ := (range y).mpr hy
    exact ⟨x,e⟩

end ZhukCSP
