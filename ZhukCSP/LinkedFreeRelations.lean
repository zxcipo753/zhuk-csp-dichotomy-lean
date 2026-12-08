import ZhukCSP.ReflexiveAbsorptionPaths

namespace ZhukCSP.Simplified

theorem BACFree.relational {X : StrategyCarrier m} (free : BACFree X) : CenterFree X.op :=
  fun C h => free.2 C (central_of_relational h)

theorem linked_full_of_free {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y] {R : X → Y → Prop}
    (free : BACFree X) (right : CenterFree Y.op) (cl : Compatible (algebra X) (algebra Y) R)
    (sd : Subdirect R) (all : ∀ x y, ∃ n, overlapPower R n x y) : ∀ x y, R x y := by
  classical
  choose length enough using all
  let n := (Finset.univ : Finset (X × X)).sup (fun p => length p.1 p.2)
  have bound (x y) : overlapPower R n x y :=
    overlap_mono sd x y (Finset.le_sup (Finset.mem_univ (x,y))) (enough x y)
  have descend (n) : (∀ x y, overlapPower R n x y) → ∀ x y, R x y := by
    induction n with
    | zero => exact shared_full_of_no_centers X.special Y.special free.1 free.relational right cl sd
    | succ n ih =>
      intro h; apply ih
      exact shared_full_of_no_centers X.special X.special free.1 free.relational free.relational
        (overlap_compatible cl n) ⟨fun x => ⟨x,overlap_refl sd _ x⟩,fun x => ⟨x,overlap_refl sd _ x⟩⟩ h
  exact descend n bound

/-- Lemma 70 for finite special-WNU algebras. A proper linked subdirect
relation forces a proper binary absorber or a generated-cross center. -/
theorem linked_not_both_free {X Y : StrategyCarrier m} [Nonempty X] [Nonempty Y] {R : X → Y → Prop}
    (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R) (linked : Linked R)
    (proper : ¬ ∀ x y, R x y) : ¬ (BACFree X ∧ BACFree Y) := by
  rintro ⟨l,r⟩; apply proper
  apply linked_full_of_free l r.relational cl sd
  intro x y
  have e := linked x y
  change (linkedCongruence cl sd).r x y
  induction e with
  | refl => exact (linkedCongruence cl sd).refl _
  | tail _ edge ih => exact (linkedCongruence cl sd).trans ih ⟨0,edge⟩

/-- For a reflexive relation on a BA- and center-free quotient, paths
inside the parent suffice even if the quotient map identifies vertices. -/
theorem reflexive_image_full {X Y : StrategyCarrier m} [Nonempty Y] {f : X → Y} (hom : X.Hom Y f)
    (onto : Function.Surjective f) (free : BACFree Y) {R : X → X → Prop}
    (cl : Compatible (algebra X) (algebra X) R) (diag : ∀ a, R a a)
    (paths : ∀ a b, Relation.EqvGen R a b) (u v : Y) :
    ∃ x y, f x = u ∧ f y = v ∧ R x y := by
  let P (u v : Y) := ∃ x y, f x = u ∧ f y = v ∧ R x y
  have cp : Compatible (algebra Y) (algebra Y) P := by
    intro s a b h; choose x y hx hy hr using h
    exact ⟨_,_,(hom s x).trans (congrArg _ (funext hx)),(hom s y).trans (congrArg _ (funext hy)),cl s x y hr⟩
  have d (a) : P a a := by obtain ⟨x,rfl⟩ := onto a; exact ⟨x,x,rfl,rfl,diag x⟩
  apply linked_full_of_free free free.relational cp ⟨fun a => ⟨a,d a⟩,fun a => ⟨a,d a⟩⟩ _ u v
  intro a b; obtain ⟨x,rfl⟩ := onto a; obtain ⟨y,rfl⟩ := onto b
  exact (eqv_iff_overlap cp d _ _).mp (map_eqv_path (f := f) (fun x y h => ⟨x,y,rfl,rfl,h⟩) (paths x y))

end ZhukCSP.Simplified
