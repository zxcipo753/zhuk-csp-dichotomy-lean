import ZhukCSP.PCEqualizerTrace

namespace ZhukCSP

/-- Every quotient color survives a finite family of identifications.
A value on each shared variable must extend to an old witness satisfying
all identifications. Private variables may have arbitrary projections. -/
theorem pc_color_after_joins {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [Fintype A] [Nonempty A] {u : Op X m} {w : Op A m} {v : ∀ i, Op (B i) m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) (iv : ∀ i, Idempotent (v i))
    {g : X → A} (hg : AlgHom (singleAlg u) (singleAlg w) g) (onto : Function.Surjective g)
    {l r : ∀ i, X → B i} (hl : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (l i))
    (hr : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (r i))
    (shared : ∀ i b, ∃ x, (∀ j, l j x = r j x) ∧ l i x = b) :
    ∀ a, ∃ x, (∀ i, l i x = r i x) ∧ g x = a := by
  classical
  have keep (F : Finset I) : ∀ a, ∃ x, (∀ i ∈ F, l i x = r i x) ∧ g x = a := by
    induction F using Finset.induction_on with
    | empty => intro a; obtain ⟨x,h⟩ := onto a; exact ⟨x,by simp,h⟩
    | insert i F _ ih =>
      let U x := ∀ j ∈ F, l j x = r j x
      let T (a : A) (b c : B i) := ∃ x, U x ∧ g x = a ∧ l i x = b ∧ r i x = c
      have cl : TripleCompatible w (v i) (v i) T := by
        intro a b c h; choose x hU h₀ h₁ h₂ using h
        refine ⟨u x,fun j hj => (hl j () x).trans ((congrArg (v j)
          (funext fun k => hU k j hj)).trans (hr j () x).symm),?_⟩
        exact ⟨(hg () x).trans (congrArg w (funext h₀)),(hl i () x).trans (congrArg _ (funext h₁)),
          (hr i () x).trans (congrArg _ (funext h₂))⟩
      have rows (a) : ∃ b c, T a b c := by
        obtain ⟨x,h,e⟩ := ih a; exact ⟨_,_,x,h,e,rfl,rfl⟩
      have diag (b) : ∃ a, T a b b := by
        obtain ⟨x,h,e⟩ := shared i b
        exact ⟨_,x,fun j _ => h j,rfl,e,(h i).symm.trans e⟩
      intro a
      obtain ⟨_,x,h,e,li,ri⟩ := zhuk_7_19 hw cf bf pc (iv i) cl rows diag a
      exact ⟨x,fun j hj => (Finset.mem_insert.mp hj).elim (fun eqn => eqn ▸ li.trans ri.symm) (h j),e⟩
  intro a
  obtain ⟨x,h,e⟩ := keep Finset.univ a
  exact ⟨x,fun i => h i (Finset.mem_univ _),e⟩

/-- Pull a PC block back to the relation obtained by gluing the shared
positions. The map represents every row satisfying the identifications. -/
theorem pc_trace_after_joins {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [Fintype X] [Finite Y] [Nonempty Y] {u : Op X m} {v : ∀ i, Op (B i) m} {w : Op Y m}
    (hu : SpecialWNU u) (iv : ∀ i, Idempotent (v i)) {f : Y → X} (hf : AlgHom (singleAlg w) (singleAlg u) f)
    {l r : ∀ i, X → B i} (hl : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (l i))
    (hr : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (r i))
    (shared : ∀ i b, ∃ x, (∀ j, l j x = r j x) ∧ l i x = b)
    (lift : ∀ x, (∀ i, l i x = r i x) → ∃ y, f y = x) {C : Set X} (pc : PCSubuniverse u C) :
    PCSubuniverse w (f ⁻¹' C) := by
  classical
  obtain ⟨n,θ,c,good,mem⟩ := pc
  rw [show f ⁻¹' C = {y | ∀ i, (θ i).r (f y) (c i)} from Set.ext (fun y => mem _)]
  apply pc_finite_inter (C := fun i => {y | (θ i).r (f y) (c i)}); intro i
  let g := Quotient.mk (θ i).toSetoid
  let op := (θ i).quotAlg.op ()
  have hg : AlgHom (singleAlg u) (singleAlg op) g := quotient_hom _
  let : Nonempty (Quotient (θ i).toSetoid) := ⟨g (f (Classical.choice inferInstance))⟩
  have hw := special_wnu_image hu hg Quotient.mk_surjective
  have onto : Function.Surjective (g ∘ f) := by
    intro a; obtain ⟨x,h,e⟩ := pc_color_after_joins hw (good i).2.2 (good i).2.1 (good i).1
      iv hg Quotient.mk_surjective hl hr shared a
    obtain ⟨y,ey⟩ := lift x h; exact ⟨y,(congrArg g ey).trans e⟩
  rw [show {y | (θ i).r (f y) (c i)} = {y | (g ∘ f) y = g (c i)} from
    Set.ext (fun _ => ⟨Quotient.sound,Quotient.exact⟩)]
  exact pc_hom_fiber hw (fun s x => (congrArg g (hf s x)).trans (hg s _)) onto
    (good i).1 (good i).2.1 (good i).2.2 _

end ZhukCSP
