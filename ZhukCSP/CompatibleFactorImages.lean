import ZhukCSP.StrongHomomorphisms

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {f : X → Y}

/-- A global factor survives further quotienting when the new identifications
already lie in its kernel. No section of the algebra map is assumed. -/
noncomputable def Factor.descend (F : Factor X) (h : X.Hom Y f) (onto : Function.Surjective f)
    (sat : ∀ a b, f a = f b → F.map a = F.map b) : Factor Y := by
  let g (y : Y) := F.map (onto y).choose
  have square (x : X) : g (f x) = F.map x := sat _ _ (onto (f x)).choose_spec
  refine ⟨F.target,g,?_,?_⟩
  · intro s y
    let x (j) := (onto (y j)).choose
    have lift : f ∘ x = y := funext fun j => (onto (y j)).choose_spec
    rw [← lift,← h,square,F.hom]
    exact congrArg _ (funext (fun j => (square (x j)).symm))
  · intro b; obtain ⟨a,rfl⟩ := F.onto b; exact ⟨f a,square a⟩

theorem Factor.descend_map (F : Factor X) (h : X.Hom Y f) (onto : Function.Surjective f)
    (sat : ∀ a b, f a = f b → F.map a = F.map b) (x : X) :
    (F.descend h onto sat).map (f x) = F.map x := sat _ _ (onto (f x)).choose_spec

/-- Forward transport of a dividing step with compatible kernel. In this
case the images are strictly nested and the factor has the original type. -/
theorem factor_step_image (h : X.Hom Y f) (onto : Function.Surjective f)
    {C B : Subalg X} {T σ} (e : StepAt (.factor T) σ C B)
    (sat : ∀ a b, f a = f b → σ.r a b) : Step (.factor T) (C.image h) (B.image h) := by
  obtain ⟨proper,F,ker,typed,star,free,q,cls⟩ := e
  have respects (a b) (eqn : f a = f b) := (ker a b).mp (sat a b eqn)
  let G := F.descend h onto respects
  have comm (x : X) : G.map (f x) = F.map x := F.descend_map h onto respects x
  have rangeEq : ((B.image h).image G.hom).elts = (B.image F.hom).elts := by
    ext y; constructor
    · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩; exact ⟨b,hb,(comm b).symm⟩
    · rintro ⟨b,hb,rfl⟩; exact ⟨f b,⟨b,hb,rfl⟩,comm b⟩
  have fibre : (C.image h).elts = {y ∈ (B.image h).elts | G.map y = q} := by
    ext y; constructor
    · rintro ⟨c,hc,rfl⟩
      obtain ⟨bc,eqn⟩ := (Set.ext_iff.mp cls c).mp hc
      exact ⟨⟨c,bc,rfl⟩,(comm c).trans eqn⟩
    · rintro ⟨⟨c,hc,rfl⟩,eqn⟩; exact ⟨c,(Set.ext_iff.mp cls c).mpr ⟨hc,(comm c).symm.trans eqn⟩,rfl⟩
  obtain ⟨sub,b,hb,out⟩ := Set.ssubset_iff_exists.mp proper
  refine ⟨G.kernel,Set.ssubset_iff_exists.mpr ⟨Set.image_mono sub,f b,⟨b,hb,rfl⟩,?_⟩,
    G,fun _ _ => Iff.rfl,typed,?_,?_,q,fibre⟩
  · intro hit
    exact out ((Set.ext_iff.mp cls b).mpr ⟨hb,(comm b).symm.trans (((Set.ext_iff.mp fibre _).mp hit).2)⟩)
  · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    rw [comm,comm]; exact star a ha b hb
  · exact (Subalg.ext rangeEq).symm ▸ free

theorem step_image_of_kernel (h : X.Hom Y f) (onto : Function.Surjective f)
    {C B : Subalg X} {T σ} (e : StepAt T σ C B) (sat : ∀ a b, f a = f b → σ.r a b) :
    C.image h = B.image h ∨ Step T (C.image h) (B.image h) := by
  cases T with
  | localStep t => exact local_step_image h ⟨σ,e⟩
  | factor t => exact Or.inr (factor_step_image h onto e sat)

def Subalg.saturate (B : Subalg X) (F : Factor X) := (B.image F.hom).preimage F.hom F.onto

theorem saturation_step (F : Factor X) {C B : Subalg X} {T σ} (e : StepAt T σ C B)
    (sat : ∀ a b, F.kernel.r a b → σ.r a b) :
    C.saturate F = B.saturate F ∨ Step T (C.saturate F) (B.saturate F) := by
  rcases step_image_of_kernel F.hom F.onto e sat with eqn | ⟨τ,t⟩
  · exact Or.inl (congrArg (fun U : Subalg F.target => U.preimage F.hom F.onto) eqn)
  · exact Or.inr ⟨τ.pull F.hom,stepAt_pull F.hom F.onto t⟩

end ZhukCSP.Simplified
