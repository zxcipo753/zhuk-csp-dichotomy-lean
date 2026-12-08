import ZhukCSP.DividingIntersections

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {f : X → Y} {B C : Subalg X} [Nonempty Y]

/-- A dividing step pins one value of its own BA- and center-free
quotient. Its joint image with a simple free quotient projecting onto Y
has singleton fibres or is the full product. -/
theorem dividing_image_simple (hom : X.Hom Y f) (free : BACFree Y) (simple : IsSimpleAlg (algebra Y))
    {T} (edge : Step (.factor T) C B) (onto : ∀ y, ∃ b ∈ B.elts, f b = y) :
    (∀ a ∈ C.elts, ∀ b ∈ C.elts, f a = f b) ∨ ∀ y, ∃ b ∈ C.elts, f b = y := by
  obtain ⟨_,_,F,_,_,_,ff,q,cls⟩ := edge
  let P := (B.image F.hom).alg
  let _ : Fintype P := P.finite
  let _ : Nonempty P := (B.image F.hom).live.to_subtype
  let R (a : Y) (d : P) := ∃ b ∈ B.elts, f b = a ∧ F.map b = d.val
  have sd : Subdirect R := by
    constructor
    · intro a; obtain ⟨b,hb,h⟩ := onto a
      exact ⟨⟨F.map b,b,hb,rfl⟩,b,hb,h,rfl⟩
    · rintro ⟨_,b,hb,rfl⟩; exact ⟨f b,b,hb,rfl,rfl⟩
  have comp : Compatible (algebra Y) (algebra P) R := by
    intro s a d rel
    choose b hb e₁ e₂ using rel
    exact ⟨X.op b,B.closed s b hb,(hom s b).trans (congrArg Y.op (funext e₁)),
      (F.hom s b).trans (congrArg F.target.op (funext e₂))⟩
  obtain ⟨b,hb⟩ := C.live
  obtain ⟨pb,fb⟩ := (Set.ext_iff.mp cls b).mp hb
  let d : P := ⟨q,b,pb,fb⟩
  rcases simple_fiber_dichotomy Y.special P.special free.1 free.relational ff.relational simple comp sd with one | full
  · left; intro x hx y hy
    obtain ⟨px,fx⟩ := (Set.ext_iff.mp cls x).mp hx
    obtain ⟨py,fy⟩ := (Set.ext_iff.mp cls y).mp hy
    exact (one d).unique ⟨x,px,rfl,fx⟩ ⟨y,py,rfl,fy⟩
  · right; intro a
    obtain ⟨x,hx,e,hq⟩ := full a d
    exact ⟨x,(Set.ext_iff.mp cls x).mpr ⟨hx,hq⟩,e⟩

/-- Every mixed history projects to a singleton or the whole simple
free image of its starting parent, even after unrelated dividing steps. -/
theorem strong_image_simple (hom : X.Hom Y f) (free : BACFree Y) (simple : IsSimpleAlg (algebra Y))
    (hist : Strong C B) (onto : ∀ y, ∃ b ∈ B.elts, f b = y) :
    (∀ a ∈ C.elts, ∀ b ∈ C.elts, f a = f b) ∨ ∀ y, ∃ b ∈ C.elts, f b = y := by
  induction hist with
  | refl => exact Or.inr onto
  | @cons C E B T edge _ ih =>
    rcases ih onto with one | full
    · exact Or.inl (fun a ha b hb => one a (edge.choose_spec.1.subset ha) b (edge.choose_spec.1.subset hb))
    cases T with
    | factor t => exact dividing_image_simple hom free simple edge full
    | localStep t =>
      let g (a : Y) : (E.image hom).alg := ⟨a,full a⟩
      have gh : Y.Hom (E.image hom).alg g := fun _ _ => Subtype.ext rfl
      have fr := free.image gh (fun z => ⟨z.val,Subtype.ext rfl⟩)
      have eqn := (local_step_image hom edge).resolve_right (no_local_step_of_free fr)
      exact Or.inr (fun a => (Set.ext_iff.mp (congrArg Subalg.elts eqn) a).mpr (full a))

/-- Clause 78(d), cardinality alternative, for every dividing congruence
of the original algebra and every mixed strong history on the other side. -/
theorem root_dividing_classes [Nonempty X] {T σ U} (step : StepAt (.factor T) σ U (Subalg.full X))
    (path : Strong C (Subalg.full X)) :
    (∀ a ∈ C.elts, ∀ b ∈ C.elts, σ.r a b) ∨ ∀ a : X, ∃ b ∈ C.elts, σ.r b a := by
  obtain ⟨_,F,ker,_,star,free,_⟩ := step
  obtain ⟨fr,all⟩ := root_factor_data F star free
  let _ : Nonempty F.target := Nonempty.map F.map inferInstance
  have onto (q) : ∃ b ∈ (Subalg.full X).elts, F.map b = q := by
    obtain ⟨b,eqn⟩ := F.onto q; exact ⟨b,trivial,eqn⟩
  rcases strong_image_simple F.hom fr (simple_of_full_star all) path onto with one | full
  · exact Or.inl (fun a ha b hb => (ker a b).mpr (one a ha b hb))
  · right; intro a; obtain ⟨b,hb,e⟩ := full (F.map a)
    exact ⟨b,hb,(ker b a).mpr e⟩

end ZhukCSP.Simplified
