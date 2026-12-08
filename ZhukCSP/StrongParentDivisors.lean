import ZhukCSP.StrongParentLinks

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B : Subalg X}

/-- Lemma 93 on any strong parent. A strict stable extension induces a larger
link congruence, so maximality makes every pair of parent labels linked.
Lemma 91 converts those ambient paths into edges of the extension. -/
theorem strong_dividing_above (hist : Strong B (Subalg.full X)) (σ : Congruence (algebra X))
    (sep : SeparatesParent B σ) (free : BACFree (B.image (factorOfCongruence X σ).hom).alg) :
    ∃ δ : Congruence (algebra X), (∀ a b, σ.r a b → δ.r a b) ∧ SeparatesParent B δ ∧
      BACFree (B.image (factorOfCongruence X δ).hom).alg ∧ ∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar δ a b := by
  classical
  obtain ⟨δ,le,sp,maximal⟩ := maximal_separating_congruence B σ sep
  let F := factorOfCongruence X δ
  have fr : BACFree (B.image F.hom).alg := free_larger_quotient B le free
  refine ⟨δ,le,sp,fr,fun a ha b hb R extn => ?_⟩
  have diag (x) := extn.contains x x (δ.refl x)
  let sd : Subdirect R := ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩
  let η := linkedCongruence extn.closed sd
  have edge {x y} (e : R x y) : η.r x y := ⟨0,y,e,diag y⟩
  have collapse : ¬ SeparatesParent B η := by
    intro se
    obtain ⟨x,y,xy,ne⟩ := extn.strict
    exact ne (maximal η (fun c d h => edge (extn.contains c d h)) se x y (edge xy))
  have paths : LabelPairs (fun x y => ∃ n, overlapPower R n x y) B F := by
    intro i j
    obtain ⟨x,bx,ex⟩ := i.property
    obtain ⟨y,by',ey⟩ := j.property
    exact ⟨x,bx,y,by',ex,ey,Classical.byContradiction (fun h => collapse ⟨x,bx,y,by',h⟩)⟩
  obtain ⟨x,_,y,_,ex,ey,xy⟩ := strong_reflexive_label_pairs extn.closed diag hist F fr paths
    ⟨F.map a,a,ha,rfl⟩ ⟨F.map b,b,hb,rfl⟩
  exact extn.stable (Quotient.exact ex) (Quotient.exact ey) xy

theorem strong_typed_divisor (hist : Strong B (Subalg.full X)) (σ : Congruence (algebra X))
    (sep : SeparatesParent B σ) (free : BACFree (B.image (factorOfCongruence X σ).hom).alg) :
    ∃ C δ, (∀ a b, σ.r a b → δ.r a b) ∧
      (StepAt (.factor .linear) δ C B ∨ StepAt (.factor .pc) δ C B) := by
  obtain ⟨δ,le,⟨a,ha,b,hb,apart⟩,fq,star⟩ := strong_dividing_above hist σ sep free
  let F := factorOfCongruence X δ
  have separate : F.map a ≠ F.map b := fun e => apart (Quotient.exact e)
  have s x hx y hy := (quotient_star_iff δ x y).mp (star x hx y hy)
  have irr : IrreducibleCongruence (equalityCongruence (algebra F.target)) := ⟨_,_,s a ha b hb,separate⟩
  have build {T} (ty : DividingType.matches T F.target) := F.fibre_step B ⟨b,hb⟩ ty s fq ⟨a,ha,separate⟩
  exact ⟨_,F.kernel,fun x y h => (factor_kernel_iff δ x y).mpr (le x y h),
    ((dividing_classification F.target).mp ⟨irr,trivial⟩).imp build build⟩

/-- Lemma 13. All four choices are steps in the original ambient algebra. -/
theorem next_at_strong_parent (hist : Strong B (Subalg.full X)) [Nontrivial B.alg] : NextBlock B := by
  classical
  by_cases free : BACFree B.alg
  · let σ := equalityCongruence (algebra X)
    obtain ⟨a,b,ne⟩ := exists_pair_ne B.alg
    have sep : SeparatesParent B σ := ⟨a.val,a.property,b.val,b.property,fun e => ne (Subtype.ext e)⟩
    obtain ⟨C,δ,_,l | p⟩ := strong_typed_divisor hist σ sep (free.image_subalg B (factorOfCongruence X σ).hom)
    · exact ⟨C,Or.inr (Or.inr (Or.inl ⟨δ,l⟩))⟩
    · exact ⟨C,Or.inr (Or.inr (Or.inr ⟨δ,p⟩))⟩
  · exact next_of_not_free B free

end ZhukCSP.Simplified

