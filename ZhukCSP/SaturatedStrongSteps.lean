import ZhukCSP.CompatibleFactorImages
import ZhukCSP.BinaryProjectionExample

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {f : X → Y}

theorem image_preimage_subalg (B : Subalg Y) (h : X.Hom Y f) (onto : Function.Surjective f) :
    (B.preimage h onto).image h = B := by
  apply Subalg.ext; exact Set.image_preimage_eq _ onto

/-- Corollary 16(t) for local types, including S. Equality cannot occur in
the forward image of strict inclusions between two saturated subalgebras. -/
theorem local_preimage_iff (h : X.Hom Y f) (onto : Function.Surjective f) {T} {B C : Subalg Y} :
    Step (.localStep T) (C.preimage h onto) (B.preimage h onto) ↔ Step (.localStep T) C B := by
  constructor
  · intro e
    have img := local_step_image h e
    rw [image_preimage_subalg _ _ _,image_preimage_subalg _ _ _] at img
    refine img.resolve_left (fun eqn => ?_)
    obtain ⟨_,strict,_⟩ := e; subst C
    exact (lt_irrefl _ strict)
  · rintro ⟨σ,e⟩; exact ⟨_,stepAt_pull h onto e⟩

/-- The strict saturation conclusion 17(e) for a dividing congruence. -/
theorem factor_saturate_strict (F : Factor X) {C B : Subalg X} {T σ} (e : StepAt (.factor T) σ C B)
    (sub : ∀ a b, F.kernel.r a b → σ.r a b) : Step (.factor T) (C.saturate F) (B.saturate F) := by
  obtain ⟨τ,t⟩ := factor_step_image F.hom F.onto e sub
  exact ⟨τ.pull F.hom,stepAt_pull F.hom F.onto t⟩

/-- The local BA/C/S assertion of Corollary 15(s). -/
theorem local_quotient_step (δ : Congruence (algebra X)) {T} {B C : Subalg X} (e : Step (.localStep T) C B) :
    let F := factorOfCongruence X δ
    C.image F.hom = B.image F.hom ∨ Step (.localStep T) (C.image F.hom) (B.image F.hom) :=
  local_step_image (factorOfCongruence X δ).hom e

/-- The scope of strictness in 17(e) matters. Under the convention that
local steps are tagged by the universal congruence, both saturations of
this proper BA step by that congruence are the whole carrier. -/
theorem local_saturation_can_collapse :
    ∃ (X : StrategyCarrier 2) (B C : Subalg X),
      StepAt (.localStep .ba) (universalCongruence (algebra X)) C B ∧
      let F := factorOfCongruence X (universalCongruence (algebra X))
      C.saturate F = B.saturate F := by
  let X : StrategyCarrier 2 := ⟨Bool,inferInstance,BinaryProjectionExample.w,BinaryProjectionExample.special⟩
  let B : Subalg X := Subalg.full X
  let ba := BinaryProjectionExample.point_absorbs false
  let C : Subalg X := ⟨{false},Set.singleton_nonempty _,ba.2.2.1⟩
  have hom : B.alg.Hom X Subtype.val := fun _ _ => rfl
  have edge : StepAt (.localStep .ba) (universalCongruence (algebra X)) C B :=
    ⟨Set.ssubset_iff_exists.mpr ⟨fun _ _ => trivial,true,trivial,Ne.symm Bool.false_ne_true⟩,
      fun _ _ => trivial,preimage_absorbs hom ba⟩
  let F := factorOfCongruence X (universalCongruence (algebra X))
  refine ⟨X,B,C,edge,Subalg.ext ?_⟩
  ext a
  exact iff_of_true ⟨false,rfl,Quotient.sound trivial⟩ ⟨a,trivial,rfl⟩

end ZhukCSP.Simplified
