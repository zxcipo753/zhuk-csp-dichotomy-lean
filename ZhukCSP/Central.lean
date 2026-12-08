import ZhukCSP.LinkedAbsorption

namespace ZhukCSP

def BinaryFree (M : Alg S A) := ∀ U : Set A, BinaryAbsorbs M U → U.Nonempty → U = Set.univ

theorem map_spike (f : A → B) (i : Fin m) (a b : A) : f ∘ spike i a b = spike i (f a) (f b) := by
  funext j; by_cases e : j = i <;> simp [spike,e]

theorem special_wnu_image {w : Op A m} {v : Op B m} (hw : SpecialWNU w) {f : A → B}
    (hf : AlgHom (singleAlg w) (singleAlg v) f) (onto : Function.Surjective f) : SpecialWNU v := by
  have sp i a b : f (w (spike i a b)) = v (spike i (f a) (f b)) := by
    exact (hf () _).trans (congrArg v (map_spike f i a b))
  refine ⟨⟨hw.1.1,?_,?_⟩,?_⟩
  · intro b; obtain ⟨a,rfl⟩ := onto b
    exact (hf () (fun _ => a)).symm.trans (congrArg f (hw.1.2.1 a))
  · intro c d i j; obtain ⟨a,rfl⟩ := onto c; obtain ⟨b,rfl⟩ := onto d
    rw [← sp,← sp,hw.1.2.2 a b i j]
  · intro c d i; obtain ⟨a,rfl⟩ := onto c; obtain ⟨b,rfl⟩ := onto d
    rw [← sp,← sp,hw.2]

theorem central_preimage [Finite A] [Finite B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    (onto : Function.Surjective f) {C : Set B} (hc : IsCentral v C) : IsCentral w (f ⁻¹' C) := by
  obtain ⟨_,K,_,_,u,R,hu,sd,hr,free,eqn⟩ := hc
  refine ⟨hw,K,inferInstance,inferInstance,u,fun a k => R (f a) k,hu,⟨fun a => sd.1 _,?_⟩,?_,free,fun a => eqn _⟩
  · intro k; obtain ⟨b,h⟩ := sd.2 k; obtain ⟨a,rfl⟩ := onto b; exact ⟨a,h⟩
  · intro s x y h
    change R (f (w x)) (u y)
    rw [show f (w x) = v (f ∘ x) from hf s x]; exact hr s _ _ h

/-- A term transitive in the witness algebra absorbs the full-fiber center, with the
same syntactic term now evaluated in the algebra on the left. -/
theorem central_absorbing [Finite A] {w : Op A m} {C : Set A} (hc : IsCentral w C) :
    Absorbing (singleAlg w) C Set.univ := by
  have sub := central_subuniverse hc
  obtain ⟨_,B,_,_,v,R,hv,sd,hr,free,eqn⟩ := hc
  let g : Term (oneOpSig m) (Fin m) := .app () Term.var
  obtain ⟨X,_,_,t,ht⟩ := exists_transitive_term
    (M := singleAlg v) (fun _ => hv.1.2.1) g hv.1 free
  apply abs_of_term (Set.subset_univ _) sub (fun _ _ _ => Set.mem_univ _) t
  intro x j _ hx
  apply (eqn _).mpr
  intro b
  obtain ⟨c,hc⟩ := sd.1 (x j)
  obtain ⟨y,hy,he⟩ := ht c b j
  rw [← he]
  apply compatible_term hr
  intro i
  by_cases e : i = j
  · subst i; rwa [hy]
  · exact (eqn _).mp (hx _ e) _

def piOp {I : Type} {B : I → Type} (v : ∀ i, Op (B i) m) : Op ((i : I) → B i) m :=
  fun x i => v i (fun j => x j i)

theorem special_wnu_pi {I : Type} {B : I → Type} [Nonempty I] {v : ∀ i, Op (B i) m}
    (h : ∀ i, SpecialWNU (v i)) : SpecialWNU (piOp v) := by
  have sp (i : Fin m) (a b : ∀ j, B j) (l : I) :
      piOp v (spike i a b) l = v l (spike i (a l) (b l)) :=
    congrArg (v l) (map_spike (fun x : ∀ j, B j => x l) i a b)
  refine ⟨⟨(h (Classical.choice inferInstance)).1.1,fun x => funext (fun l => (h l).1.2.1 _),?_⟩,?_⟩
  · intro a b i j; funext l; rw [sp,sp,(h l).1.2.2]
  · intro a b i; funext l; rw [sp,sp,(h l).2]

/-- A proper absorber in a finite product gives an absorber in a factor. Freeze all
but one coordinate at a member, then change coordinates one at a time. -/
theorem binaryFree_pi {I : Type} [Fintype I] {B : I → Type} {v : ∀ i, Op (B i) m}
    (hi : ∀ i, Idempotent (v i)) (free : ∀ i, BinaryFree (singleAlg (v i))) :
    BinaryFree (singleAlg (piOp v)) := by
  classical
  intro U hu hne
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have ch (a : ∀ i, B i) (ha : a ∈ U) (i : I) (b : B i) : Function.update a i b ∈ U := by
    let f : B i → ∀ j, B j := Function.update a i
    have hf : AlgHom (singleAlg (v i)) (singleAlg (piOp v)) f := by
      intro s z; funext j; by_cases e : j = i
      · subst j; simp [f,singleAlg,piOp,Function.comp_def]
      · simp [f,singleAlg,piOp,Function.comp_def,Function.update_of_ne e]
        exact (hi j _).symm
    have he := free i (f ⁻¹' U) (preimage_absorbs hf hu)
      ⟨a i, by change Function.update a i (a i) ∈ U; simpa using ha⟩
    exact (show b ∈ f ⁻¹' U from he.symm ▸ Set.mem_univ b)
  have extend (s : Finset I) : ∃ a ∈ U, ∀ i ∈ s, a i = x i := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨a,ha⟩ := hne; exact ⟨a,ha,by simp⟩
    | insert i s _ ih =>
      obtain ⟨a,ha,h⟩ := ih
      refine ⟨_,ch a ha i (x i),?_⟩
      intro j hj; by_cases e : j = i
      · subst j; simp
      · rw [Function.update_of_ne e]; exact h j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨a,ha,h⟩ := extend Finset.univ
  exact (funext (fun i => h i (Finset.mem_univ _))) ▸ ha

/-- Projection through a compatible subdirect relation. Testing the identity tuple of
the finite witness power forces one common lift for every witness coordinate. -/
theorem central_projection [Finite A] [Finite B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) {R : A → B → Prop} (hr : Compatible (singleAlg w) (singleAlg v) R)
    (sd : Subdirect R) {C : Set B} (hc : IsCentral v C) (ne : C.Nonempty) :
    IsCentral w {a | ∃ b ∈ C, R a b} := by
  classical
  obtain ⟨_,K,_,_,u,W,hu,sw,hW,free,eqn⟩ := hc
  let q : Op (K → K) m := piOp (fun _ => u)
  let E (a : A) (z : K → K) := ∃ b, R a b ∧ ∀ i, W b (z i)
  refine ⟨hw,K → K,inferInstance,inferInstance,q,E,special_wnu_pi (fun _ => hu),⟨?_,?_⟩,?_,
    binaryFree_pi (fun _ => hu.1.2.1) (fun _ => free),?_⟩
  · intro a; obtain ⟨b,hab⟩ := sd.1 a; obtain ⟨k,hk⟩ := sw.1 b
    exact ⟨fun _ => k,b,hab,fun _ => hk⟩
  · intro z; obtain ⟨b,hb⟩ := ne; obtain ⟨a,ha⟩ := sd.2 b
    exact ⟨a,b,ha,fun i => (eqn _).mp hb _⟩
  · intro s x y h; choose b hb hb' using h
    exact ⟨v b,hr s _ _ hb,fun i => hW s _ _ (fun j => hb' j i)⟩
  · intro a; constructor
    · rintro ⟨b,hb,hab⟩ z; exact ⟨b,hab,fun i => (eqn _).mp hb _⟩
    · intro h; obtain ⟨b,hab,hb⟩ := h id; exact ⟨b,(eqn _).mpr hb,hab⟩

def prodOp (w : Op A m) (v : Op B m) : Op (A × B) m :=
  fun x => (w (Prod.fst ∘ x), v (Prod.snd ∘ x))

theorem special_wnu_prod {w : Op A m} {v : Op B m} (hw : SpecialWNU w) (hv : SpecialWNU v) :
    SpecialWNU (prodOp w v) := by
  refine ⟨⟨hw.1.1,fun a => Prod.ext (hw.1.2.1 _) (hv.1.2.1 _),?_⟩,?_⟩
  · intro a b i j
    simp only [prodOp,map_spike,hw.1.2.2 _ _ i j,hv.1.2.2 _ _ i j]
  · intro a b i
    simp only [prodOp,map_spike,hw.2,hv.2]

theorem binaryFree_prod {w : Op A m} {v : Op B m} (hw : Idempotent w) (hv : Idempotent v)
    (fw : BinaryFree (singleAlg w)) (fv : BinaryFree (singleAlg v)) :
    BinaryFree (singleAlg (prodOp w v)) := by
  intro U hU ⟨⟨a,b⟩,hab⟩
  have left (b : B) : AlgHom (singleAlg w) (singleAlg (prodOp w v)) (fun a => (a,b)) :=
    fun _ _ => Prod.ext rfl (hv _).symm
  have right (a : A) : AlgHom (singleAlg v) (singleAlg (prodOp w v)) (fun b => (a,b)) :=
    fun _ _ => Prod.ext (hw _).symm rfl
  have h1 := fw _ (preimage_absorbs (left b) hU) ⟨a,hab⟩
  apply Set.eq_univ_iff_forall.mpr
  rintro ⟨c,d⟩
  have hcb : (c,b) ∈ U := (show c ∈ (fun z => (z,b)) ⁻¹' U from h1.symm ▸ Set.mem_univ _)
  have h2 := fv _ (preimage_absorbs (right c) hU) ⟨b,hcb⟩
  exact (show d ∈ (fun z => (c,z)) ⁻¹' U from h2.symm ▸ Set.mem_univ _)

theorem central_inter [Finite A] {w : Op A m} {C D : Set A} (hc : IsCentral w C)
    (hd : IsCentral w D) (ne : (C ∩ D).Nonempty) : IsCentral w (C ∩ D) := by
  obtain ⟨hw,K,_,_,v,R,hv,sd,hr,fr,eqn⟩ := hc
  obtain ⟨_,L,_,_,u,Q,hu,sd',hq,fr',eqn'⟩ := hd
  refine ⟨hw,K × L,inferInstance,inferInstance,prodOp v u,fun a p => R a p.1 ∧ Q a p.2,
    special_wnu_prod hv hu,⟨?_,?_⟩,?_,binaryFree_prod hv.1.2.1 hu.1.2.1 fr fr',?_⟩
  · intro a; obtain ⟨k,hk⟩ := sd.1 a; obtain ⟨l,hl⟩ := sd'.1 a; exact ⟨(k,l),hk,hl⟩
  · rintro ⟨k,l⟩; obtain ⟨a,ha⟩ := ne; exact ⟨a,(eqn _).mp ha.1 k,(eqn' _).mp ha.2 l⟩
  · intro s x y h; exact ⟨hr s _ _ (fun i => (h i).1),hq s _ _ (fun i => (h i).2)⟩
  · intro a; constructor
    · exact fun h p => ⟨(eqn _).mp h.1 _,(eqn' _).mp h.2 _⟩
    · exact fun h => ⟨(eqn _).mpr (fun k => (h (k,Classical.choice inferInstance)).1),
        (eqn' _).mpr (fun l => (h (Classical.choice inferInstance,l)).2)⟩

theorem central_product [Fintype A] [Fintype B] {w : Op A m} {v : Op B m} {C : Set A} {D : Set B}
    (hc : IsCentral w C) (hd : IsCentral v D) (nc : C.Nonempty) (nd : D.Nonempty) :
    IsCentral (prodOp w v) (C ×ˢ D) := by
  obtain ⟨c,hc'⟩ := nc; obtain ⟨d,hd'⟩ := nd
  have hw := special_wnu_prod hc.1 hd.1
  have hf : AlgHom (singleAlg (prodOp w v)) (singleAlg w) Prod.fst := fun _ _ => rfl
  have hg : AlgHom (singleAlg (prodOp w v)) (singleAlg v) Prod.snd := fun _ _ => rfl
  exact central_inter (central_preimage hw hf (fun a => ⟨(a,d),rfl⟩) hc)
    (central_preimage hw hg (fun b => ⟨(c,b),rfl⟩) hd) ⟨(c,d),hc',hd'⟩

theorem central_power [Fintype A] {I : Type} [DecidableEq I] [Fintype I] [Nonempty I] {w : Op A m}
    {C : Set A} (hc : IsCentral w C) :
    IsCentral (piOp (fun _ : I => w)) {x | ∀ i, x i ∈ C} := by
  classical
  obtain ⟨hw,K,_,_,u,R,hu,sd,hr,fr,eqn⟩ := hc
  refine ⟨special_wnu_pi (fun _ => hw),I → K,inferInstance,inferInstance,piOp (fun _ => u),
    fun x y => ∀ i, R (x i) (y i),special_wnu_pi (fun _ => hu),⟨?_,?_⟩,?_,
    binaryFree_pi (fun _ => hu.1.2.1) (fun _ => fr),?_⟩
  · intro x; exact ⟨fun i => (sd.1 (x i)).choose,fun i => (sd.1 (x i)).choose_spec⟩
  · intro y; exact ⟨fun i => (sd.2 (y i)).choose,fun i => (sd.2 (y i)).choose_spec⟩
  · exact fun s x y h i => hr s _ _ (fun j => h j i)
  · intro x; exact ⟨fun h y i => (eqn _).mp (h i) _,fun h i => (eqn _).mpr (fun k => h (fun _ => k) i)⟩

end ZhukCSP
