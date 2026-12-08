import ZhukCSP.StrongParentSeparation
import ZhukCSP.TypedFactorImages

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {B C D : Subalg X}

/-- The common relation of all ambient divisors of the specified type whose
stars contain the parent square. The family may initially be indexed by a predicate. -/
def parentTagKernel (t : DividingType) (P : Subalg X) : Congruence (algebra X) where
  r := StarTagAgreement t P
  iseqv := ⟨fun x σ _ => σ.refl x,fun h σ s => σ.symm (h σ s),
    fun h g σ s => σ.trans (h σ s) (g σ s)⟩
  compat := fun k x y h σ s => σ.compat k x y (fun i => h i σ s)

theorem pull_parent_star_tag {f : X → Y} (hom : X.Hom Y f) (onto : Function.Surjective f)
    {t τ} (tag : ParentStarTag t (B.image hom) τ) : ParentStarTag t B (τ.pull hom) := by
  let H := (factorOfCongruence Y τ).precomp hom onto
  let G := factorOfCongruence X (τ.pull hom)
  have eqn (x y : X) : G.kernel.r x y ↔ H.kernel.r x y :=
    (factor_kernel_iff (τ.pull hom) x y).trans (factor_kernel_iff τ (f x) (f y)).symm
  have irr : IrreducibleCongruence G.kernel := congruence_ext_rel eqn ▸ H.irreducible_iff.mpr tag.1.1
  exact ⟨DividingType.transfer tag.1 (G.irreducible_iff.mp irr) (G.linear_iff_of_kernel H eqn).symm,
    fun x bx y by' => (star_pull_iff hom onto τ x y).mpr (tag.2 _ ⟨x,bx,rfl⟩ _ ⟨y,by',rfl⟩)⟩

/-- The kernel is maximal under inclusion among congruences separating
the two sets. The sets may have several elements in a quotient fibre. -/
def MaximalSeparator (C D : Subalg X) (σ : Congruence (algebra X)) : Prop :=
  (∀ x ∈ C.elts, ∀ y ∈ D.elts, ¬ σ.r x y) ∧
  ∀ τ : Congruence (algebra X), (∀ x y, σ.r x y → τ.r x y) →
    (∀ x ∈ C.elts, ∀ y ∈ D.elts, ¬ τ.r x y) → ∀ x y, τ.r x y → σ.r x y

/-- Lemma 25 whenever the MT step survives in the quotient by the maximal
separator. One quotient tag distinguishes each pair outside the kernel. -/
theorem maximal_separator_tag [Nonempty X] (F : Factor X)
    (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (step : MultiStep t (C.image F.hom) (B.image F.hom)) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) {a b} (diff : ¬ F.kernel.r a b) :
    ∃ σ, ParentStarTag t B σ ∧ (∀ x y, F.kernel.r x y → σ.r x y) ∧ ¬ σ.r a b := by
  classical
  obtain ⟨z,bz,dz⟩ := hit
  let _ : Nonempty F.target := ⟨F.map z⟩
  let η := (parentTagKernel t (B.image F.hom)).pull F.hom
  have sub (x y) (h : F.kernel.r x y) : η.r x y := by
    change F.map x = F.map y at h
    change (parentTagKernel t (B.image F.hom)).r (F.map x) (F.map y)
    rw [h]
  have dis : ¬ ((C.image F.hom).elts ∩ (D.image F.hom).elts).Nonempty := by
    rintro ⟨q,⟨c,cc,ec⟩,d,dd,ed⟩
    exact sep.1 c cc d dd (ec.trans ed.symm)
  have avoid (c) (cc : c ∈ C.elts) (d) (dd : d ∈ D.elts) : ¬ η.r c d :=
    multi_separated_by_star_tags (forward_strong_root F.hom F.onto br) (forward_strong_root F.hom F.onto dr)
      step ⟨F.map z,⟨z,bz,rfl⟩,⟨z,dz,rfl⟩⟩ dis _ ⟨c,cc,rfl⟩ _ ⟨d,dd,rfl⟩
  have off : ¬ StarTagAgreement t (B.image F.hom) (F.map a) (F.map b) := fun e => diff (sep.2 η sub avoid a b e)
  unfold StarTagAgreement at off
  push Not at off
  obtain ⟨τ,tag,miss⟩ := off
  refine ⟨τ.pull F.hom,pull_parent_star_tag F.hom F.onto tag,?_,miss⟩
  intro x y (e : F.map x = F.map y)
  change τ.r (F.map x) (F.map y)
  rw [e]

/-- Finite intersection form of Lemma 25 for an S-free image of the parent.
The indexing set consists of off-kernel pairs in the original finite algebra. -/
theorem maximal_separator_finite_meet [Nonempty X] (F : Factor X)
    (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (step : MultiStep t C B) (free : SFree (B.image F.hom).alg)
    (hit : (B.elts ∩ D.elts).Nonempty) (sep : MaximalSeparator C D F.kernel) :
    ∃ (I : Type) (_ : Fintype I) (σ : I → Congruence (algebra X)),
      (∀ i, ParentStarTag t B (σ i)) ∧ ∀ x y, F.kernel.r x y ↔ ∀ i, (σ i).r x y := by
  classical
  let I := {z : X × X // ¬ F.kernel.r z.1 z.2}
  let img := typed_multi_image F.hom F.onto br free step
  have get (i : I) := maximal_separator_tag F br dr img hit sep i.property
  choose σ tagged above omitPair using get
  exact ⟨I,Fintype.ofFinite I,σ,tagged,fun x y =>
    ⟨fun h i => above i x y h,fun all => Classical.byContradiction fun off => omitPair ⟨(x,y),off⟩ (all _)⟩⟩

end ZhukCSP.Simplified

