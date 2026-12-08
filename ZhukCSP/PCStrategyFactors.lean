import ZhukCSP.CentralFamilies
import ZhukCSP.KeyTheorem
import Mathlib.Data.Fintype.Sigma

namespace ZhukCSP

theorem pc_univ [Finite A] (w : Op A m) : PCSubuniverse w Set.univ :=
  ⟨0,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),fun _ => ⟨fun _ j => Fin.elim0 j,fun _ => trivial⟩⟩

/-- Finite intersections of PC blocks flatten into one family of quotient
congruences. The index type of the intersection can be empty. -/
theorem pc_finite_inter {I : Type} [Fintype I] [Finite A] {w : Op A m}
    {C : I → Set A} (hc : ∀ i, PCSubuniverse w (C i)) : PCSubuniverse w {a | ∀ i, a ∈ C i} := by
  classical
  choose n θ rep good mem using hc
  let e := Fintype.equivFin ((i : I) × Fin (n i))
  refine ⟨_,fun j => θ (e.symm j).1 (e.symm j).2,fun j => rep (e.symm j).1 (e.symm j).2,
    fun j => good _ _,fun a => ⟨fun h j => (mem _ _).mp (h _) _,?_⟩⟩
  intro h i; apply (mem i a).mpr
  intro j
  have g := h (e ⟨i,j⟩)
  change (θ (e.symm (e ⟨i,j⟩)).1 (e.symm (e ⟨i,j⟩)).2).r a
    (rep (e.symm (e ⟨i,j⟩)).1 (e.symm (e ⟨i,j⟩)).2) at g
  rwa [e.symm_apply_apply] at g

theorem polynomiallyComplete_of_equiv {M : Alg S X} {N : Alg S Y} (e : X ≃ Y)
    (hf : AlgHom M N e) (pc : PolynomiallyComplete N) : PolynomiallyComplete M := by
  intro k f
  obtain ⟨t,ht⟩ := pc k (fun y => e (f (e.symm ∘ y)))
  let lift : Fin k ⊕ Y → Term S (Fin k ⊕ X) := Sum.elim (fun i => .var (.inl i))
    (fun b => .var (.inr (e.symm b)))
  refine ⟨t.subst lift,fun x => e.injective ?_⟩
  rw [Term.eval_subst,hom_term hf]
  have eqn : (e ∘ fun i => (lift i).eval M (Sum.elim x id)) = Sum.elim (e ∘ x) id := by
    funext i; cases i with | inl => rfl | inr b => exact e.apply_symm_apply b
  rw [eqn,ht]
  simp [Function.comp_def]

/-- The fiber of an epimorphism onto an eligible PC algebra has the
original congruence-based definition of a PC subuniverse. -/
theorem pc_hom_fiber [Finite A] [Finite B] {w : Op A m} {v : Op B m}
    (hv : SpecialWNU v) {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    (onto : Function.Surjective f) (pc : PolynomiallyComplete (singleAlg v))
    (bf : BinaryFree (singleAlg v)) (cf : CenterFree v) (b : B) :
    PCSubuniverse w {a | f a = b} := by
  obtain ⟨a,rfl⟩ := onto b
  let θ := kernelCongruence hf
  let e := kernelEquiv hf onto
  have hom := kernelEquiv_hom hf onto
  have reflect (U : Set (Quotient θ.toSetoid)) (h : e '' U = Set.univ) : U = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr; intro x
    obtain ⟨y,hy,eqn⟩ := (Set.eq_univ_iff_forall.mp h) (e x)
    exact e.injective eqn ▸ hy
  refine ⟨1,fun _ => θ,fun _ => a,fun _ => ⟨polynomiallyComplete_of_equiv e hom pc,?_,?_⟩,
    fun x => ⟨fun h _ => h,fun h => h 0⟩⟩
  · intro U h ne; exact reflect U (bf _ (image_absorbs hom e.surjective h) (ne.image e))
  · intro U h ne
    have eh : AlgHom (singleAlg (θ.quotAlg.op ())) (singleAlg v) e := fun _ z => hom () z
    exact reflect U (cf _ (central_image_onto hv eh e.surjective h ne) (ne.image e))

/-- One PC coordinate restricts an arbitrary center-free coordinate either
to the full carrier or to a fiber of a surjective homomorphism. -/
theorem pc_neighbor_fiber [Fintype A] [Fintype B] [Nonempty B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (hv : SpecialWNU v) (ca : CenterFree w) (cb : CenterFree v)
    (bf : BinaryFree (singleAlg v)) (pc : PolynomiallyComplete (singleAlg v))
    {R : A → B → Prop} (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R) (b : B) :
    PCSubuniverse w {a | R a b} := by
  classical
  rcases pc_subdirect_function_or_full hw hv ca bf pc hr sd with unique | full
  · let f (a) := (unique a).exists.choose
    have eqn (a c) : R a c ↔ f a = c :=
      ⟨fun h => (unique a).unique (unique a).exists.choose_spec h,
        fun h => h ▸ (unique a).exists.choose_spec⟩
    have onto (c) : ∃ a, f a = c := by obtain ⟨a,h⟩ := sd.2 c; exact ⟨a,(eqn a c).mp h⟩
    have hom : AlgHom (singleAlg w) (singleAlg v) f := fun s x =>
      (eqn _ _).mp (hr s x (f ∘ x) (fun i => (eqn _ _).mpr rfl))
    rw [show {a | R a b} = {a | f a = b} from Set.ext (fun a => eqn a b)]
    exact pc_hom_fiber hv hom onto pc bf cb b
  · rw [show {a | R a b} = Set.univ from Set.eq_univ_iff_forall.mpr (fun a => full a b)]
    exact pc_univ w

end ZhukCSP
