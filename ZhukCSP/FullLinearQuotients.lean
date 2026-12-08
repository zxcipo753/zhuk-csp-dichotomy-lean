import ZhukCSP.FullStarLinearity
import ZhukCSP.AbsorbingDividingSteps
import ZhukCSP.LinearStrategyBlocks

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- The individual congruences in condition (4) of Theorem 44. -/
def FullStarLinear (σ : Congruence (algebra X)) : Prop :=
  LinearEquality (factorOfCongruence X σ).target ∧ ∀ a b, congruenceStar σ a b

/-- Lemma 11 for a congruence on the original algebra, with the quotient
map explicitly available as a prime coordinate and with the same kernel. -/
theorem full_linear_coordinate {σ : Congruence (algebra X)} (h : FullStarLinear σ) :
    ∃ c : PrimeSumCoordinate X.op, ∀ a b, σ.r a b ↔ c.label a = c.label b := by
  let F := factorOfCongruence X σ
  have total (a b : F.target) : congruenceStar (equalityCongruence (algebra F.target)) a b := by
    obtain ⟨x,rfl⟩ := F.onto a; obtain ⟨y,rfl⟩ := F.onto b
    exact (quotient_star_iff σ x y).mp (h.2 x y)
  obtain ⟨p,hp,e,sum⟩ := full_star_linear_prime h.1 total
  have hom : AlgHom (algebra F.target) (singleAlg (sumOp (K := ZMod p) (m+2))) e := fun _ x => sum x
  refine ⟨⟨p,hp,e ∘ F.map,e.surjective.comp F.onto,
    fun s x => (congrArg e (F.hom s x)).trans (hom s (F.map ∘ x))⟩,fun a b => ?_⟩
  exact (factor_kernel_iff σ a b).symm.trans e.injective.eq_iff.symm

theorem full_linear_of_coordinate (c : PrimeSumCoordinate X.op) :
    FullStarLinear (kernelCongruence c.hom) := by
  let _ : Fact c.prime.Prime := ⟨c.primality⟩
  let e := kernelEquiv c.hom c.onto
  have hom := kernelEquiv_hom c.hom c.onto
  have hv := special_wnu_image X.special c.hom c.onto
  refine ⟨linear_of_prime_presentation c.primality e (fun x => hom () x),fun a b => ?_⟩
  exact (star_pull_iff c.hom c.onto (equalityCongruence _) a b).mpr
    (prime_equality_star c.prime m hv.1.2.1 _ _)

/-- The exact congruence in 44(4) is the existing prime kernel. -/
theorem full_linear_intersection (a b : X) :
    (∀ σ : Congruence (algebra X), FullStarLinear σ → σ.r a b) ↔ (primeKernel X.op).r a b := by
  constructor
  · intro all p hp f onto hom
    let c : PrimeSumCoordinate X.op := ⟨p,hp.out,f,onto,hom⟩
    exact all _ (full_linear_of_coordinate c)
  · intro h σ hs
    obtain ⟨c,det⟩ := full_linear_coordinate hs
    let _ : Fact c.prime.Prime := ⟨c.primality⟩
    exact (det a b).mpr (h c.prime c.label c.onto c.hom)

/-- A finite family suffices even though the definition quantifies over
all ambient congruences. A coordinate is selected for each ordered pair
of distinguishable values. The family may be empty. -/
theorem finite_full_linear_coordinates (X : StrategyCarrier m) :
    ∃ (I : Type) (_ : Fintype I) (c : I → PrimeSumCoordinate X.op), ∀ a b,
      (∀ σ : Congruence (algebra X), FullStarLinear σ → σ.r a b) ↔ ∀ i, (c i).label a = (c i).label b := by
  classical
  let I := {z : X × X // ¬ (primeKernel X.op).r z.1 z.2}
  have pick (i : I) : ∃ c : PrimeSumCoordinate X.op, c.label i.val.1 ≠ c.label i.val.2 := by
    by_contra! agree
    exact i.property ((primeCoordinates_kernel ..).mpr (funext agree))
  choose c hc using pick
  refine ⟨I,inferInstance,c,fun a b => (full_linear_intersection a b).trans ⟨fun h i => ?_,fun all => ?_⟩⟩
  · exact congrFun ((primeCoordinates_kernel ..).mp h) (c i)
  · by_contra ne
    let i : I := ⟨(a,b),ne⟩
    exact hc i (all i)

end ZhukCSP.Simplified
