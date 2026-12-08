import ZhukCSP.CentralBox

namespace ZhukCSP

theorem central_univ [Finite A] [Nonempty A] {w : Op A m} (hw : SpecialWNU w) :
    IsCentral w Set.univ := by
  let v : Op Unit m := fun _ => ()
  refine ⟨hw,Unit,inferInstance,inferInstance,v,fun _ _ => True,
    ⟨⟨hw.1.1,fun _ => rfl,fun _ _ _ _ => rfl⟩,fun _ _ _ => rfl⟩,
    ⟨fun _ => ⟨(),trivial⟩,fun _ => ⟨Classical.choice inferInstance,trivial⟩⟩,
    fun _ _ _ _ => trivial,?_,fun _ => iff_of_true trivial (fun _ => trivial)⟩
  rintro U _ ⟨a,ha⟩
  exact Set.eq_univ_iff_forall.mpr (fun b => (Subsingleton.elim a b) ▸ ha)

theorem central_finite_inter [Finite X] {v : Op X m} (hv : SpecialWNU v)
    {I : Type} [Finite I] {C : I → Set X} (hc : ∀ i, IsCentral v (C i))
    (hit : ∃ x, ∀ i, x ∈ C i) : IsCentral v {x | ∀ i, x ∈ C i} := by
  classical
  obtain ⟨x,hx⟩ := hit
  let : Nonempty X := ⟨x⟩
  let := Fintype.ofFinite I
  have aux (F : Finset I) : IsCentral v {a | ∀ i ∈ F, a ∈ C i} := by
    induction F using Finset.induction_on with
    | empty => simpa using central_univ hv
    | insert i F _ ih =>
      have e : {a | ∀ j ∈ insert i F, a ∈ C j} = C i ∩ {a | ∀ j ∈ F, a ∈ C j} := by ext; simp
      rw [e]
      exact central_inter (hc i) ih ⟨x,hx i,fun j _ => hx j⟩
  simpa using aux Finset.univ

theorem central_image_onto [Finite X] [Finite A] {v : Op X m} {w : Op A m}
    (hw : SpecialWNU w) {f : X → A} (hf : AlgHom (singleAlg v) (singleAlg w) f)
    (onto : Function.Surjective f) {C : Set X} (hc : IsCentral v C) (ne : C.Nonempty) :
    IsCentral w (f '' C) := by
  apply central_projection (R := fun a x => f x = a) hw _ ⟨onto,fun x => ⟨_,rfl⟩⟩ hc ne
  exact fun s a x h => (hf s x).trans (congrArg (w) (funext h))

/-- A finite family of inhabited centers, possibly in different algebras,
has one common ternary absorption term. Take a term for their product and
evaluate it in one coordinate at a time. -/
theorem common_central_term {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] {w : ∀ i, Op (A i) m} {C : ∀ i, Set (A i)}
    (hc : ∀ i, IsCentral (w i) (C i)) (ne : ∀ i, (C i).Nonempty) :
    ∃ t : Term (oneOpSig m) (Fin 3), ∀ i, AbsorbsWith (singleAlg (w i)) t (C i) Set.univ := by
  classical
  choose a ha using ne
  let U : I → Set ((i : I) → A i) := fun i => {x | x i ∈ C i}
  have hom (i : I) : AlgHom (singleAlg (piOp w)) (singleAlg (w i)) (fun x => x i) := fun _ _ => rfl
  have onto (i : I) (b : A i) : ∃ x : (j : I) → A j, x i = b := ⟨Function.update a i b,by simp⟩
  have each (i) : IsCentral (piOp w) (U i) :=
    central_preimage (special_wnu_pi (fun j => (hc j).1)) (hom i) (onto i) (hc i)
  have all := central_finite_inter (special_wnu_pi (fun i => (hc i).1)) each ⟨a,ha⟩
  obtain ⟨_,_,_,_,t,abs⟩ := central_ternary_absorbs all
  refine ⟨t,fun i x j _ good => ?_⟩
  let z (k : Fin 3) := Function.update a i (x k)
  have hz (k) (e : k ≠ j) (l : I) : z k ∈ U l := by
    change Function.update a i (x k) l ∈ C l
    by_cases eqn : l = i
    · subst l; simpa using good k e
    · simpa [eqn] using ha l
  have h := abs z j (fun _ => trivial) hz i
  change (t.eval (singleAlg (piOp w)) z) i ∈ C i at h
  have he := hom_term (hom i) t z
  simpa [he,Function.comp_def,z] using h

/-- Pairwise feasibility for a heterogeneous family of center pins. -/
theorem central_family_hit {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] {w : ∀ i, Op (A i) m} {C : ∀ i, Set (A i)}
    (hc : ∀ i, IsCentral (w i) (C i)) {M : Alg (oneOpSig m) X}
    {f : ∀ i, X → A i} (hom : ∀ i, AlgHom M (singleAlg (w i)) (f i))
    (pairs : ∀ i j, ∃ x, f i x ∈ C i ∧ f j x ∈ C j) : ∃ x, ∀ i, f i x ∈ C i := by
  obtain ⟨t,abs⟩ := common_central_term hc (fun i => by obtain ⟨x,h,_⟩ := pairs i i; exact ⟨_,h⟩)
  obtain ⟨x,_,h⟩ := ternary_box_of_pairs hom t abs (R := Set.univ) (fun _ _ _ => trivial)
    (by obtain ⟨i⟩ := ‹Nonempty I›; obtain ⟨x,_⟩ := pairs i i; exact ⟨x,trivial⟩)
    (fun i j => by obtain ⟨x,h⟩ := pairs i j; exact ⟨x,trivial,h⟩)
  exact ⟨x,h⟩

end ZhukCSP
