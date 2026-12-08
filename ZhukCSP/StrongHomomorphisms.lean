import ZhukCSP.StrongSubalgebras

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {f : X → Y}

theorem LocalType.pull (T : LocalType) (hom : X.Hom Y f) (onto : Function.Surjective f)
    {C : Set Y} (h : T.block Y C) : T.block X (f ⁻¹' C) := by
  cases T with
  | ba => exact preimage_absorbs hom h
  | central => exact central_preimage hom h
  | strong =>
    obtain ⟨G,sub,⟨b,hb⟩,ba,c⟩ := h
    obtain ⟨a,rfl⟩ := onto b
    exact ⟨f ⁻¹' G,Set.preimage_mono sub,⟨a,hb⟩,preimage_absorbs hom ba,central_preimage hom c⟩

theorem LocalType.map (T : LocalType) (hom : X.Hom Y f) (onto : Function.Surjective f)
    {C : Set X} (h : T.block X C) : T.block Y (f '' C) := by
  cases T with
  | ba => exact image_absorbs hom onto h
  | central => exact central_image hom onto (fun _ => X.special.1.2.1) h
  | strong =>
    obtain ⟨G,sub,ne,ba,c⟩ := h
    exact ⟨f '' G,Set.image_mono sub,ne.image f,image_absorbs hom onto ba,
      central_image hom onto (fun _ => X.special.1.2.1) c⟩

theorem Factor.image_pull (F : Factor Y) (B : Subalg Y) (h : X.Hom Y f) (onto : Function.Surjective f) :
    (B.preimage h onto).image (F.precomp h onto).hom = B.image F.hom := by
  apply Subalg.ext
  ext q
  exact ⟨fun ⟨x,hx,e⟩ => ⟨f x,hx,e⟩,fun ⟨y,hy,e⟩ => by obtain ⟨x,rfl⟩ := onto y; exact ⟨x,hy,e⟩⟩

/-- Lemma 14(bt), including the original ambient congruence pulled back along f. -/
theorem stepAt_pull (h : X.Hom Y f) (onto : Function.Surjective f)
    {C B : Subalg Y} {T σ} (e : StepAt T σ C B) :
    StepAt T (σ.pull h) (C.preimage h onto) (B.preimage h onto) := by
  obtain ⟨small,e⟩ := e
  obtain ⟨sub,b,hb,out⟩ := Set.ssubset_iff_exists.mp small
  obtain ⟨a,rfl⟩ := onto b
  refine ⟨Set.ssubset_iff_exists.mpr ⟨Set.preimage_mono sub,a,hb,out⟩,?_⟩
  cases T with
  | localStep t =>
    let g (x : (B.preimage h onto).alg) : B.alg := ⟨f x.val,x.property⟩
    have hg : (B.preimage h onto).alg.Hom B.alg g := fun s x => Subtype.ext (h s _)
    have sur : Function.Surjective g := by
      rintro ⟨y,hy⟩; obtain ⟨x,rfl⟩ := onto y; exact ⟨⟨x,hy⟩,rfl⟩
    exact ⟨fun x y => e.1 (f x) (f y),t.pull hg sur e.2⟩
  | factor t =>
    obtain ⟨F,ker,ty,star,free,q,cls⟩ := e
    exact ⟨F.precomp h onto,fun x y => ker (f x) (f y),ty,fun x hx y hy => star _ hx _ hy,
      (F.image_pull B h onto).symm ▸ free,q,Set.ext (fun x => Set.ext_iff.mp cls (f x))⟩

theorem strong_pull (h : X.Hom Y f) (onto : Function.Surjective f) {C B : Subalg Y} (s : Strong C B) :
    Strong (C.preimage h onto) (B.preimage h onto) := by
  induction s with
  | refl => exact .refl _
  | cons e _ ih => obtain ⟨σ,e⟩ := e; exact .cons ⟨σ.pull h,stepAt_pull h onto e⟩ ih

theorem multi_pull (h : X.Hom Y f) (onto : Function.Surjective f) {T} {C B : Subalg Y}
    (s : MultiStep T C B) : MultiStep T (C.preimage h onto) (B.preimage h onto) := by
  obtain ⟨n,F,edge,mem⟩ := s
  refine ⟨n,fun i => (F i).preimage h onto,fun i => ?_,fun x => mem (f x)⟩
  obtain ⟨σ,e⟩ := edge i
  exact ⟨σ.pull h,stepAt_pull h onto e⟩

/-- Lemma 14(fs). Forward images of local steps can become equal. -/
theorem local_step_image (h : X.Hom Y f) {C B : Subalg X} {T} (s : Step (.localStep T) C B) :
    C.image h = B.image h ∨ Step (.localStep T) (C.image h) (B.image h) := by
  classical
  obtain ⟨σ,proper,_,typed⟩ := s
  by_cases e : (C.image h).elts = (B.image h).elts
  · exact Or.inl (Subalg.ext e)
  let g (x : B.alg) : (B.image h).alg := ⟨f x.val,⟨x.val,x.property,rfl⟩⟩
  have hom : B.alg.Hom (B.image h).alg g := fun s x => Subtype.ext (h s _)
  have sur : Function.Surjective g := by
    rintro ⟨y,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  have members : g '' (Subtype.val ⁻¹' C.elts) = Subtype.val ⁻¹' (C.image h).elts := by
    ext y; exact ⟨fun ⟨x,hx,eqn⟩ => ⟨x.val,hx,congrArg Subtype.val eqn⟩,
      fun ⟨x,hx,eqn⟩ => ⟨⟨x,proper.subset hx⟩,hx,Subtype.ext eqn⟩⟩
  exact Or.inr ⟨universalCongruence _,Set.ssubset_iff_subset_ne.mpr ⟨Set.image_mono proper.subset,e⟩,
    fun _ _ => trivial,members ▸ T.map hom sur typed⟩

end ZhukCSP.Simplified
