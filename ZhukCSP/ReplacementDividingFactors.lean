import ZhukCSP.DividingCongruenceJoins

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B : Subalg X}

/-- A refinement is only required on B to compare its two quotient images. -/
theorem free_of_parent_refinement (B : Subalg X) (F G : Factor X)
    (le : ∀ x ∈ B.elts, ∀ y ∈ B.elts, F.map x = F.map y → G.map x = G.map y)
    (free : BACFree (B.image F.hom).alg) : BACFree (B.image G.hom).alg := by
  let Q := (B.image F.hom).alg
  let H := (B.image G.hom).alg
  choose rep mem eqn using fun i : Q => i.property
  let g (i : Q) : H := ⟨_,rep i,mem i,rfl⟩
  have spec (i : Q) (x) (bx : x ∈ B.elts) (fx : F.map x = i.val) : (g i).val = G.map x :=
    le _ (mem i) _ bx ((eqn i).trans fx.symm)
  have hom : Q.Hom H g := by
    intro s v; apply Subtype.ext
    exact (spec (Q.op v) _ (B.closed s _ (fun j => mem (v j)))
      ((F.hom s _).trans (congrArg F.target.op (funext (fun j => eqn (v j)))))).trans (G.hom s _)
  apply free.image hom
  rintro ⟨_,x,bx,rfl⟩; exact ⟨⟨_,x,bx,rfl⟩,Subtype.ext (spec _ x bx rfl)⟩

/-- The nonlinked case of Lemma 94 produces an ambient replacement factor
above θ. It agrees with F on all history-kernel pairs and has a reflexive
bridge to F. -/
theorem replacement_divisor [Nonempty X] (h : TaggedHistory (Subalg.full X) B) (F : Factor X)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (θ : Congruence (algebra X))
    (miss : ¬ LabelPairs θ.r B F) :
    ∃ G : Factor X, (∀ x y, θ.r x y → G.map x = G.map y) ∧
      (∀ x y, h.kernel.r x y → (F.map x = F.map y ↔ G.map x = G.map y)) ∧
      DividingType.dividing.matches G.target ∧ BACFree (B.image G.hom).alg ∧
      (∀ x ∈ B.elts, ∀ y ∈ B.elts,
        congruenceStar (equalityCongruence (algebra G.target)) (G.map x) (G.map y)) ∧
      AdjacentCongruences F.kernel G.kernel := by
  classical
  let φ := infCongruence F.kernel h.kernel
  let δ := joinCongruence θ φ
  have same := dividing_join_on_tags h F star free θ miss
  have sep : SeparatesParent B δ := by
    by_contra empty
    apply miss; intro i j
    obtain ⟨x,bx,ex⟩ := i.property; obtain ⟨y,by',ey⟩ := j.property
    have xy : δ.r x y := Classical.byContradiction (fun no => empty ⟨x,bx,y,by',no⟩)
    exact ⟨x,bx,x,bx,ex,((same x y (h.fixed x y bx by')).mp xy).trans ey,θ.refl x⟩
  let D := factorOfCongruence X δ
  have df : BACFree (B.image D.hom).alg := free_of_parent_refinement B F D
    (fun x bx y by' e => Quotient.sound ((same x y (h.fixed x y bx by')).mpr e)) free
  obtain ⟨τ,le,sp,fr,st⟩ := strong_dividing_above h.strong δ sep df
  let G := factorOfCongruence X τ
  have upper : ¬ LabelPairs τ.r B F := by
    intro covers
    obtain ⟨a,ba,b,bb,apart⟩ := sp
    obtain ⟨x,bx,y,by',ex,ey,xy⟩ := covers ⟨F.map a,a,ba,rfl⟩ ⟨F.map b,b,bb,rfl⟩
    exact apart (τ.trans (le a x ((same a x (h.fixed a x ba bx)).mpr ex.symm))
      (τ.trans xy (le y b ((same y b (h.fixed y b by' bb)).mpr ey))))
  have agree (x y) (k : h.kernel.r x y) : F.map x = F.map y ↔ G.map x = G.map y :=
    ⟨fun e => Quotient.sound (le x y ((same x y k).mpr e)),
      fun e => parent_kernel_bound h F star free τ upper x y (Quotient.exact e) k⟩
  obtain ⟨a,ba,b,bb,ne⟩ := sp
  have k := h.fixed a b ba bb
  have off : G.map a ≠ G.map b := fun e => ne (Quotient.exact e)
  have gs x hx y hy := (quotient_star_iff τ x y).mp (st x hx y hy)
  exact ⟨G,fun x y e => Quotient.sound (le x y (join_left θ φ e)),agree,⟨⟨_,_,gs a ba b bb,off⟩,trivial⟩,
    fr,gs,adjacent_of_equal_intersection h.kernel F.kernel G.kernel agree ⟨a,b,k,fun e => off ((agree a b k).mp e)⟩⟩

end ZhukCSP.Simplified

