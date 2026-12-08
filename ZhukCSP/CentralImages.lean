import ZhukCSP.GeometricCenters

namespace ZhukCSP.Simplified

theorem image_closed {M : Alg S A} {N : Alg S B} {f : A → B} (h : AlgHom M N f)
    {U : Set A} (cl : IsSubuniverse M U) : IsSubuniverse N (f '' U) := by
  intro s x hx
  choose y hy eqn using hx
  exact ⟨_,cl s y hy,(h s y).trans (congrArg (N.op s) (funext eqn))⟩

/-- A minimal relative generator in a disjoint subalgebra separates its
entire square from the two generated arms (arXiv:2005.00593, Lemma 6.7). -/
theorem cross_avoids_subalgebra [Finite A] {M : Alg S A} (hi : M.Idem) {C E : Set A}
    (c : Central M C) (ec : IsSubuniverse M E) (ne : E.Nonempty) (dis : ∀ a ∈ E, a ∉ C) :
    ∃ b ∈ E, ∀ x ∈ E, ∀ y ∈ E, (x,y) ∉ generated (M.prod M) (arms C b) := by
  classical
  let _ := Fintype.ofFinite A
  let _ : Nonempty E := ne.to_subtype
  let K (a : A) := generated M (insert a C)
  obtain ⟨b,hmin⟩ := Finite.exists_min (fun z : E => (K z.val).toFinset.card)
  have self (z : A) : z ∈ K z := generated_contains _ _ (Set.mem_insert _ _)
  have inc (z : A) : C ⊆ K z := fun _ hx => generated_contains _ _ (Set.mem_insert_of_mem _ hx)
  have recover {z : A} (hz : z ∈ E) (inK : z ∈ K b) {D : Set A}
      (cl : IsSubuniverse M D) (inside : C ⊆ D) (hd : z ∈ D) : b.val ∈ D := by
    have sub : K z ⊆ K b := generated_le (generated_closed _ _) (Set.insert_subset inK (inc _))
    have eqn := Set.toFinset_inj.mp (Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr sub) (hmin ⟨z,hz⟩))
    have hb : b.val ∈ K z := eqn.symm ▸ self b
    exact generated_le cl (Set.insert_subset hd inside) hb
  let R (x y : A) := (x,y) ∈ generated (M.prod M) (arms C b.val)
  have compatible : Compatible M M R := fun s x y hx => generated_closed _ _ s (fun i => (x i,y i)) hx
  have within {x y} (h : R x y) : x ∈ K b ∧ y ∈ K b := by
    apply generated_le (U := K b ×ˢ K b)
      (fun s x hx => ⟨generated_closed _ _ s _ (fun i => (hx i).1),generated_closed _ _ s _ (fun i => (hx i).2)⟩) _ h
    rintro ⟨x,y⟩ (⟨rfl,hy⟩ | ⟨hx,rfl⟩)
    · exact ⟨self _,inc _ hy⟩
    · exact ⟨inc _ hx,self _⟩
  refine ⟨b,b.property,fun x hx y hy edge => ?_⟩
  let D := {d | ∃ z ∈ E, R z d}
  have dc : IsSubuniverse M D := by
    intro s x hx
    choose z hz hr using hx
    exact ⟨_,ec s z hz,compatible s z x hr⟩
  have mem : b.val ∈ D := recover hy (within edge).2 dc
    (fun d hd => ⟨b,b.property,generated_contains _ _ (Or.inl ⟨rfl,hd⟩)⟩) ⟨x,hx,edge⟩
  obtain ⟨z,hz,rz⟩ := mem
  apply c.excludes b.val (dis _ b.property)
  exact recover hz (within rz).1 (D := {s | R s b.val})
    (fun s x hx => hi s b ▸ compatible s x (fun _ => b.val) hx)
    (fun d hd => generated_contains _ _ (Or.inr ⟨hd,rfl⟩)) rz

theorem central_image [Finite A] {M : Alg S A} {N : Alg S B} {f : A → B} (h : AlgHom M N f)
    (onto : Function.Surjective f) (hi : M.Idem) {C : Set A} (c : Central M C) : Central N (f '' C) := by
  obtain ⟨k,hk⟩ := c.absorbs
  refine ⟨⟨k,image_absorbs h onto hk⟩,fun b miss edge => ?_⟩
  let E := {x | f x = b}
  have ec : IsSubuniverse M E := by
    intro s x hx
    change f (M.op s x) = b
    obtain ⟨a,rfl⟩ := onto b
    exact (h s x).trans ((congrArg (N.op s) (funext hx)).trans
      ((h s fun _ => a).symm.trans (congrArg f (hi s a))))
  obtain ⟨a,ha,no⟩ := cross_avoids_subalgebra hi c ec (onto b) (fun x hx hc => miss ⟨x,hc,hx⟩)
  let g (p : A × A) := (f p.1,f p.2)
  have hom : AlgHom (M.prod M) (N.prod N) g :=
    fun s x => Prod.ext (h s fun i => (x i).1) (h s fun i => (x i).2)
  have inImage : (b,b) ∈ g '' generated (M.prod M) (arms C a) := by
    apply generated_le (image_closed hom (generated_closed _ _)) _ edge
    rintro ⟨x,y⟩ (⟨rfl,z,hz,rfl⟩ | ⟨⟨z,hz,rfl⟩,rfl⟩)
    · exact ⟨(a,z),generated_contains _ _ (Or.inl ⟨rfl,hz⟩),Prod.ext ha rfl⟩
    · exact ⟨(z,a),generated_contains _ _ (Or.inr ⟨hz,rfl⟩),Prod.ext rfl ha⟩
  obtain ⟨⟨x,y⟩,xy,eqn⟩ := inImage
  exact no x (congrArg Prod.fst eqn) y (congrArg Prod.snd eqn) xy

end ZhukCSP.Simplified
