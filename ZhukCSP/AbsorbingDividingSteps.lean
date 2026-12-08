import ZhukCSP.RelativeDividingFactors

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

theorem quotient_star_iff (δ : Congruence (algebra X)) (a b : X) :
    congruenceStar δ a b ↔ congruenceStar (equalityCongruence (algebra (factorOfCongruence X δ).target))
      ((factorOfCongruence X δ).map a) ((factorOfCongruence X δ).map b) := by
  let F := factorOfCongruence X δ
  have extn {θ φ : Congruence (algebra X)} (agree : ∀ x y, θ.r x y ↔ φ.r x y) : θ = φ := by
    obtain ⟨θ,_⟩ := θ; obtain ⟨φ,_⟩ := φ; cases Setoid.ext agree; rfl
  have ker : F.kernel = δ := extn (factor_kernel_iff δ)
  calc
    congruenceStar δ a b ↔ congruenceStar F.kernel a b := by rw [ker]
    _ ↔ _ := F.star_iff a b

/-- The selected global congruence in 93 gives an actual strict L- or
PC-step, with its kernel extending the original congruence. -/
theorem typed_dividing_extension (B : Subalg X) (σ : Congruence (algebra X)) (sep : SeparatesParent B σ)
    (free : BACFree (B.image (factorOfCongruence X σ).hom).alg)
    (restricts : ∀ R : X → X → Prop, Compatible (algebra X) (algebra X) R → (∀ a, R a a) →
      ∀ a b : B.elts, Relation.EqvGen R a.val b.val → Relation.EqvGen (fun x y : B.elts => R x.val y.val) a b) :
    ∃ C δ, (∀ a b, σ.r a b → δ.r a b) ∧
      (StepAt (.factor .linear) δ C B ∨ StepAt (.factor .pc) δ C B) := by
  obtain ⟨δ,le,⟨a,ha,b,hb,apart⟩,fq,star⟩ := dividing_above B σ sep free restricts
  let F := factorOfCongruence X δ
  have separate : F.map a ≠ F.map b := fun e => apart (Quotient.exact e)
  have s x hx y hy := (quotient_star_iff δ x y).mp (star x hx y hy)
  have irr : IrreducibleCongruence (equalityCongruence (algebra F.target)) := ⟨_,_,s a ha b hb,separate⟩
  have build {T} (ty : DividingType.matches T F.target) := F.fibre_step B ⟨b,hb⟩ ty s fq ⟨a,ha,separate⟩
  exact ⟨_,F.kernel,fun x y h => (factor_kernel_iff δ x y).mpr (le x y h),
    ((dividing_classification F.target).mp ⟨irr,trivial⟩).imp build build⟩

/-- Lemma 13 for every nontrivial absorbing parent in its original ambient
algebra. The dividing congruence is constructed on that ambient algebra. -/
theorem next_at_absorbing_parent (B : Subalg X) [Nontrivial B.alg] (ab : Absorbing (algebra X) B.elts Set.univ) :
    NextBlock B := by
  classical
  by_cases free : BACFree B.alg
  · let σ := equalityCongruence (algebra X)
    obtain ⟨a,b,ne⟩ := exists_pair_ne B.alg
    have sep : SeparatesParent B σ := ⟨a.val,a.property,b.val,b.property,fun e => ne (Subtype.ext e)⟩
    obtain ⟨C,δ,_,l | p⟩ := typed_dividing_extension B σ sep (free.image_subalg B (factorOfCongruence X σ).hom)
      (fun _ cl diag => path_inside_absorber (fun _ => X.special.1.2.1) cl diag ab)
    · exact ⟨C,Or.inr (Or.inr (Or.inl ⟨δ,l⟩))⟩
    · exact ⟨C,Or.inr (Or.inr (Or.inr ⟨δ,p⟩))⟩
  · exact next_of_not_free B free

theorem next_after_local_history [Nonempty X] (B : Subalg X) [Nontrivial B.alg]
    (path : AbsorptionChain B (Subalg.full X)) : NextBlock B := next_at_absorbing_parent B path.absorbs

end ZhukCSP.Simplified
