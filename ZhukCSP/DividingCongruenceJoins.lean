import ZhukCSP.StrongParentDivisors

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B : Subalg X}

def congruenceComposite (θ φ : Congruence (algebra X)) (x y : X) := ∃ z, θ.r x z ∧ φ.r z y

theorem composite_closed (θ φ : Congruence (algebra X)) :
    Compatible (algebra X) (algebra X) (congruenceComposite θ φ) := by
  intro s x y h; choose z xz zy using h
  exact ⟨X.op z,θ.compat s _ _ xz,φ.compat s _ _ zy⟩

theorem composite_refl (θ φ : Congruence (algebra X)) (x : X) : congruenceComposite θ φ x x :=
  ⟨x,θ.refl x,φ.refl x⟩

def joinCongruence (θ φ : Congruence (algebra X)) : Congruence (algebra X) :=
  linkedCongruence (composite_closed θ φ)
    ⟨fun x => ⟨x,composite_refl θ φ x⟩,fun x => ⟨x,composite_refl θ φ x⟩⟩

theorem join_left (θ φ : Congruence (algebra X)) {x y} (h : θ.r x y) : (joinCongruence θ φ).r x y :=
  ⟨0,y,⟨y,h,φ.refl _⟩,composite_refl θ φ y⟩

theorem join_right (θ φ : Congruence (algebra X)) {x y} (h : φ.r x y) : (joinCongruence θ φ).r x y :=
  ⟨0,y,⟨x,θ.refl _,h⟩,composite_refl θ φ y⟩

theorem join_least {θ φ η : Congruence (algebra X)} (l : ∀ x y, θ.r x y → η.r x y)
    (r : ∀ x y, φ.r x y → η.r x y) {x y} (p : (joinCongruence θ φ).r x y) : η.r x y := by
  have walk := (eqv_iff_overlap (composite_closed θ φ) (composite_refl θ φ) x y).mpr p
  clear p
  induction walk with
  | rel x y e => obtain ⟨z,lz,rz⟩ := e; exact η.trans (l x z lz) (r z y rz)
  | refl => exact η.refl _
  | symm _ _ _ ih => exact η.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact η.trans ih₁ ih₂

/-- Lemma 92(2). Failure to cover a pair of parent labels forces containment
on the intersection with the entire history kernel. -/
theorem parent_kernel_bound [Nonempty X] (h : TaggedHistory (Subalg.full X) B) (F : Factor X)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (θ : Congruence (algebra X))
    (miss : ¬ LabelPairs θ.r B F) : ∀ x y, θ.r x y → h.kernel.r x y → F.map x = F.map y := by
  intro x y xy k
  by_contra apart
  let K := infCongruence θ h.kernel
  obtain ⟨w,hw,eqn⟩ := h.parent_lift F K star free (fun _ _ e => e.2) ⟨x,y,⟨xy,k⟩,apart⟩
  exact miss (fun i j => ⟨w i,(hw i).1,w j,(hw j).1,(hw i).2,(hw j).2,(eqn i j).1⟩)

/-- Lemma 92(4). The join with the restricted dividing kernel agrees with that
kernel on all pairs in the meet of the tags. -/
theorem dividing_join_on_tags [Nonempty X] (h : TaggedHistory (Subalg.full X) B) (F : Factor X)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (θ : Congruence (algebra X))
    (miss : ¬ LabelPairs θ.r B F) :
    let φ := infCongruence F.kernel h.kernel
    ∀ x y, h.kernel.r x y → ((joinCongruence θ φ).r x y ↔ F.map x = F.map y) := by
  intro φ
  let δ := joinCongruence θ φ
  have bound := parent_kernel_bound h F star free θ miss
  have separated : SeparatesParent B F.kernel := by
    by_contra all
    apply miss; intro i j
    obtain ⟨x,bx,ex⟩ := i.property; obtain ⟨y,by',ey⟩ := j.property
    have eqn : F.map x = F.map y := Classical.byContradiction (fun ne => all ⟨x,bx,y,by',ne⟩)
    exact ⟨x,bx,x,bx,ex,eqn.trans ey,θ.refl _⟩
  have noPairs : ¬ LabelPairs δ.r B F := by
    intro paths
    have pairs := strong_reflexive_label_pairs (composite_closed θ φ) (composite_refl θ φ) h.strong F free paths
    obtain ⟨a,ba,b,bb,apart⟩ := separated
    obtain ⟨x,bx,y,by',ex,ey,z,xz,zy⟩ := pairs ⟨F.map a,a,ba,rfl⟩ ⟨F.map b,b,bb,rfl⟩
    have eqn := bound x z xz (h.kernel.trans (h.fixed x y bx by') (h.kernel.symm zy.2))
    exact apart (ex.symm.trans (eqn.trans (zy.1.trans ey)))
  have upper := parent_kernel_bound h F star free δ noPairs
  exact fun x y k => ⟨fun e => upper x y e k,fun e => join_right θ φ ⟨e,k⟩⟩

end ZhukCSP.Simplified

