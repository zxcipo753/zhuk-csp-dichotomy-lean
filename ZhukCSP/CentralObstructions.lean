import ZhukCSP.GeometricTernary
import ZhukCSP.CentralFamilies

namespace ZhukCSP.Simplified

/-- A finite family of inhabited centers, possibly in different algebras,
has one common ternary absorption term. Take a term for their product and
evaluate it in one coordinate at a time. -/
theorem geometric_common_ternary {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] {w : ∀ i, Op (A i) m} {C : ∀ i, Set (A i)}
    (idem : ∀ i, Idempotent (w i)) (hc : ∀ i, Central (singleAlg (w i)) (C i)) (ne : ∀ i, (C i).Nonempty) :
    ∃ t : Term (oneOpSig m) (Fin 3), ∀ i, AbsorbsWith (singleAlg (w i)) t (C i) Set.univ := by
  classical
  choose a ha using ne
  let U : I → Set ((i : I) → A i) := fun i => {x | x i ∈ C i}
  have hom (i : I) : AlgHom (singleAlg (piOp w)) (singleAlg (w i)) (fun x => x i) := fun _ _ => rfl
  have all := central_box hom hc
  obtain ⟨_,_,_,_,t,abs⟩ := geometric_ternary_absorbs (fun a => funext (fun i => idem i (a i))) all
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
theorem geometric_pairwise_intersection {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] {w : ∀ i, Op (A i) m} {C : ∀ i, Set (A i)}
    (idem : ∀ i, Idempotent (w i)) (hc : ∀ i, Central (singleAlg (w i)) (C i)) {M : Alg (oneOpSig m) X}
    {f : ∀ i, X → A i} (hom : ∀ i, AlgHom M (singleAlg (w i)) (f i))
    (pairs : ∀ i j, ∃ x, f i x ∈ C i ∧ f j x ∈ C j) : ∃ x, ∀ i, f i x ∈ C i := by
  obtain ⟨t,abs⟩ := geometric_common_ternary idem hc (fun i => by obtain ⟨x,h,_⟩ := pairs i i; exact ⟨_,h⟩)
  obtain ⟨x,_,h⟩ := ternary_box_of_pairs hom t abs (R := Set.univ) (fun _ _ _ => trivial)
    (by obtain ⟨i⟩ := ‹Nonempty I›; obtain ⟨x,_⟩ := pairs i i; exact ⟨x,trivial⟩)
    (fun i j => by obtain ⟨x,h⟩ := pairs i j; exact ⟨x,trivial,h⟩)
  exact ⟨x,h⟩


/-- In the central case of 21 and 22, every minimal infeasible family
of at least two pins has exactly two pins. The witness algebra can already
have been restricted to all the parent subuniverses. -/
theorem minimal_central_pair {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] {w : ∀ i, Op (A i) m} {C : ∀ i, Set (A i)}
    (idem : ∀ i, Idempotent (w i)) (hc : ∀ i, Central (singleAlg (w i)) (C i))
    {M : Alg (oneOpSig m) X} {f : ∀ i, X → A i} (hom : ∀ i, AlgHom M (singleAlg (w i)) (f i))
    (two : 2 ≤ Fintype.card I) (miss : ¬ ∃ x, ∀ i, f i x ∈ C i)
    (deleted : ∀ k, ∃ x, ∀ i, i ≠ k → f i x ∈ C i) : Fintype.card I = 2 := by
  classical
  by_contra ne
  apply miss
  apply geometric_pairwise_intersection idem hc hom
  intro i j
  have sz : ({i,j} : Finset I).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨k,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i,j} : Finset I)) (t := Finset.univ) (by rw [Finset.card_univ]; omega)
  obtain ⟨x,h⟩ := deleted k
  exact ⟨x,h i (fun e => out (e ▸ Finset.mem_insert_self _ _)),
    h j (fun e => out (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

/-- An irredundant obstruction cannot contain both a binary-absorbing and
a central pin. The other pins need only be subuniverses. -/
theorem mixed_pins_intersect [Finite X] {M : Alg S X} (idem : M.Idem) {I : Type}
    {B : I → Set X} (closed : ∀ i, IsSubuniverse M (B i)) {i j : I} (ne : i ≠ j)
    (ba : BinaryAbsorbs M (B i)) (ce : Central M (B j))
    (deleted : ∀ k, ∃ x, ∀ l, l ≠ k → x ∈ B l) : ∃ x, ∀ i, x ∈ B i := by
  classical
  let U : Set X := {x | ∀ l, l ≠ i → l ≠ j → x ∈ B l}
  have cu : IsSubuniverse M U := fun s z hz l hi hj => closed l s z (fun k => hz k l hi hj)
  let N : Alg S U := ⟨fun s z => ⟨M.op s (fun k => (z k).val),cu s _ (fun k => (z k).property)⟩⟩
  have hom : AlgHom N M Subtype.val := fun _ _ => rfl
  have idn : N.Idem := fun s z => Subtype.ext (idem s z.val)
  obtain ⟨a,ha⟩ := deleted j; obtain ⟨b,hb⟩ := deleted i
  obtain ⟨x,hx,hy⟩ := binary_meets_central idn (preimage_absorbs hom ba) (central_preimage hom ce)
    ⟨⟨a,fun l _ h => ha l h⟩,ha i ne⟩ ⟨⟨b,fun l h _ => hb l h⟩,hb j ne.symm⟩
  exact ⟨x.val,fun l => by
    by_cases hi : l = i
    · subst l; exact hx
    by_cases hj : l = j
    · subst l; exact hy
    exact x.property l hi hj⟩

end ZhukCSP.Simplified
