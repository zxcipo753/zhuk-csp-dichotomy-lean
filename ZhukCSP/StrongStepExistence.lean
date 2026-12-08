import ZhukCSP.StrongFactorSteps

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- The four choices allowed in Lemma 13. -/
def NextBlock (B : Subalg X) : Prop :=
  ∃ C, Step (.localStep .ba) C B ∨ Step (.localStep .central) C B ∨
    Step (.factor .linear) C B ∨ Step (.factor .pc) C B

theorem local_block_lift (B : Subalg X) {T : LocalType} {U : Set B.alg}
    (live : U.Nonempty) (small : U ≠ Set.univ) (cl : IsSubuniverse (algebra B.alg) U)
    (typed : T.block B.alg U) : ∃ C, Step (.localStep T) C B := by
  let f : B.alg → X := Subtype.val
  have h : B.alg.Hom X f := fun _ _ => rfl
  let C : Subalg X := ⟨f '' U,live.image f,image_closed h cl⟩
  have mem : Subtype.val ⁻¹' C.elts = U :=
    Set.preimage_image_eq U Subtype.val_injective
  obtain ⟨b,hb⟩ := Classical.not_forall.mp (fun all => small (Set.eq_univ_iff_forall.mpr all))
  refine ⟨C,universalCongruence _,Set.ssubset_iff_exists.mpr ⟨?_,b.val,b.property,?_⟩,fun _ _ => trivial,mem ▸ typed⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.property
  · intro e; exact hb (show b ∈ U from mem ▸ (show b ∈ Subtype.val ⁻¹' C.elts from e))

theorem next_of_not_free (B : Subalg X) (nf : ¬ BACFree B.alg) : NextBlock B := by
  classical
  by_cases b : BinaryFree (algebra B.alg)
  · have c : ¬ ∀ U : Set B.alg, Central (algebra B.alg) U → U.Nonempty → U = Set.univ :=
      fun all => nf ⟨b,all⟩
    push Not at c
    obtain ⟨U,cen,live,small⟩ := c
    obtain ⟨_,ab⟩ := cen.absorbs
    obtain ⟨C,st⟩ := local_block_lift B (T := .central) live small ab.2.2.1 cen
    exact ⟨C,Or.inr (Or.inl st)⟩
  · unfold BinaryFree at b; push Not at b
    obtain ⟨U,ba,live,small⟩ := b
    obtain ⟨C,st⟩ := local_block_lift B (T := .ba) live small ba.2.2.1 ba
    exact ⟨C,Or.inl st⟩

theorem next_of_dividing_factor (B : Subalg X) (F : Factor X) (free : BACFree B.alg)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts, congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    {a b : X} (ha : a ∈ B.elts) (hb : b ∈ B.elts) (ne : F.map a ≠ F.map b) :
    NextBlock B := by
  have irr : IrreducibleCongruence (equalityCongruence (algebra F.target)) := ⟨_,_,star a ha b hb,ne⟩
  have alt := (dividing_classification F.target).mp ⟨irr,trivial⟩
  have block {T} (typed : DividingType.matches T F.target) :=
    F.fibre_step B ⟨b,hb⟩ typed star (free.image_subalg B F.hom) ⟨a,ha,ne⟩
  exact ⟨_,Or.inr (Or.inr (alt.imp (fun l => ⟨_,block l⟩) (fun p => ⟨_,block p⟩)))⟩

/-- Lemma 13 with the whole algebra as parent. The congruence in the
factor alternatives lives on the specified ambient algebra. -/
theorem next_at_root [Nontrivial X] : NextBlock (Subalg.full X) := by
  classical
  let B := Subalg.full X
  by_cases free : BACFree B.alg
  · have h : B.alg.Hom X Subtype.val := fun _ _ => rfl
    have onto : Function.Surjective (Subtype.val : B.alg → X) := fun x => ⟨⟨x,trivial⟩,rfl⟩
    obtain ⟨F,non,star⟩ := full_star_factor (free.image h onto)
    obtain ⟨p,q,ne⟩ := non
    obtain ⟨a,rfl⟩ := F.onto p; obtain ⟨b,rfl⟩ := F.onto q
    exact next_of_dividing_factor B F free (fun x _ y _ => star (F.map x) (F.map y)) trivial trivial ne
  · exact next_of_not_free B free

end ZhukCSP.Simplified
