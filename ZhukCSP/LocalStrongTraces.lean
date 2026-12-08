import ZhukCSP.StrongHomomorphisms

namespace ZhukCSP.Simplified

variable {X Y Z : StrategyCarrier m}

inductive AbsorptionChain {X : StrategyCarrier m} : Subalg X → Subalg X → Prop
  | refl (U) : AbsorptionChain U U
  | cons {U V W T} (kind : T = LocalType.ba ∨ T = .central)
      (edge : Step (.localStep T) U V) (previous : AbsorptionChain V W) : AbsorptionChain U W

theorem AbsorptionChain.strong {U V : Subalg X} (h : AbsorptionChain U V) : Strong U V := by
  induction h with
  | refl => exact .refl _
  | cons _ e _ ih => exact .cons e ih

theorem AbsorptionChain.trans {U V W : Subalg X} (h : AbsorptionChain U V) (g : AbsorptionChain V W) :
    AbsorptionChain U W := by
  induction h with
  | refl => exact g
  | cons ty e _ ih => exact .cons ty e (ih g)

theorem AbsorptionChain.map {U V : Subalg X} (s : AbsorptionChain U V) {f : X → Y} (h : X.Hom Y f) :
    AbsorptionChain (U.image h) (V.image h) := by
  induction s with
  | refl => exact .refl _
  | cons ty e _ ih =>
    rcases local_step_image h e with same | edge
    · exact same ▸ ih
    · exact .cons ty edge ih

def Subalg.trace (P : Subalg X) (U : Subalg Y) {f : X → Y} (h : X.Hom Y f)
    (live : ∃ x ∈ P.elts, f x ∈ U.elts) : Subalg X where
  elts := {x ∈ P.elts | f x ∈ U.elts}
  live := live
  closed := by
    intro s x hx
    refine ⟨P.closed s _ (fun i => (hx i).1),?_⟩
    rw [h s]; exact U.closed s _ (fun i => (hx i).2)

/-- The BA and central clauses of Lemma 20(t), also along any homomorphism
into the ambient algebra. An inhabited proper trace keeps its type. -/
theorem local_trace_step (P : Subalg X) {U V : Subalg Y} {T} {f : X → Y} (h : X.Hom Y f)
    (kind : T = LocalType.ba ∨ T = .central) (s : Step (.localStep T) U V)
    (live : ∃ x ∈ P.elts, f x ∈ U.elts) :
    let inside := (Classical.choose_spec s).1.subset
    let A := P.trace U h live
    let B := P.trace V h (by obtain ⟨x,p,u⟩ := live; exact ⟨x,p,inside u⟩)
    A = B ∨ Step (.localStep T) A B := by
  classical
  intro sub A B
  by_cases eqn : A.elts = B.elts
  · exact Or.inl (Subalg.ext eqn)
  let g (a : B.alg) : V.alg := ⟨f a.val,a.property.2⟩
  have hg : B.alg.Hom V.alg g := fun s x => Subtype.ext (h s _)
  have eqset : (Subtype.val ⁻¹' A.elts : Set B.alg) = g ⁻¹' (Subtype.val ⁻¹' U.elts) := by
    ext x; exact ⟨And.right,fun hx => ⟨x.property.1,hx⟩⟩
  refine Or.inr ⟨universalCongruence _,Set.ssubset_iff_subset_ne.mpr ⟨fun _ hx => ⟨hx.1,sub hx.2⟩,eqn⟩,
    fun _ _ => trivial,?_⟩
  have block := (Classical.choose_spec s).2.2
  rw [eqset]
  rcases kind with rfl | rfl
  · exact preimage_absorbs hg block
  · exact central_preimage hg block

theorem absorption_trace (P : Subalg X) {U V : Subalg Y} {f : X → Y} (h : X.Hom Y f)
    (chain : AbsorptionChain U V) (live : ∃ x ∈ P.elts, f x ∈ U.elts) :
    ∃ parentLive, AbsorptionChain (P.trace U h live) (P.trace V h parentLive) := by
  induction chain with
  | refl => exact ⟨live,.refl _⟩
  | cons kind edge _ ih =>
    have sub := (Classical.choose_spec edge).1.subset
    obtain ⟨x,p,u⟩ := live
    obtain ⟨v,more⟩ := ih ⟨x,p,sub u⟩
    refine ⟨v,?_⟩
    rcases local_trace_step P h kind edge ⟨x,p,u⟩ with same | proper
    · exact same ▸ more
    · exact .cons kind proper more

end ZhukCSP.Simplified
