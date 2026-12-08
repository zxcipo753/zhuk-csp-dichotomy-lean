import ZhukCSP.StrategyCarriers

namespace ZhukCSP.StrategyCarrier

variable {X Y Z : StrategyCarrier m}

/-- The inverse image has the original type. The map of the restricted
algebras is again admissible, so a whole sequence can be pulled back. -/
theorem Admissible.restrict {f : X → Y} (good : Admissible f)
    {K : StrategyKind (m+2)} {U : Set Y} (typed : Block K Y U) (hit : (f ⁻¹' U).Nonempty) :
    ∃ h : Block K X (f ⁻¹' U), Admissible
      (restrictMap (f := f) (cu := K.closed Y.special.1.2.1 typed) (cx := K.closed X.special.1.2.1 h)) := by
  induction good with
  | @onto A B g hom sur =>
    obtain ⟨a,ha⟩ := hit
    let : Nonempty B := ⟨g a⟩
    have range : IsCentral B.op (Set.range g) := (Set.range_eq_univ.mpr sur) ▸ central_univ B.special
    refine ⟨K.trace (L := .central) B.special A.special hom range typed ⟨a,ha⟩,
      Admissible.onto (restrictMap_hom hom) ?_⟩
    intro b
    obtain ⟨x,hx⟩ := sur b.val
    exact ⟨⟨x,(congrArg (· ∈ U) hx).mpr b.property⟩,Subtype.ext hx⟩
  | @block A B g hom L range =>
    have h := K.trace B.special A.special hom range typed hit
    let cu := K.closed B.special.1.2.1 typed
    let cx := K.closed A.special.1.2.1 h
    refine ⟨h,Admissible.block (K := L) (restrictMap_hom hom) ?_⟩
    rw [restrictMap_range]
    apply L.trace (L := K) B.special (B.sub U cu).special (g := Subtype.val) (fun _ _ => rfl)
    · rwa [Subtype.range_coe]
    · exact range
    · obtain ⟨a,ha⟩ := hit; exact ⟨⟨g a,ha⟩,a,rfl⟩
  | @comp A B C g j gj gg ihj ihg =>
    obtain ⟨a,ha⟩ := hit
    obtain ⟨hj,rj⟩ := ihj typed ⟨g a,ha⟩
    obtain ⟨hg,rg⟩ := ihg hj ⟨a,ha⟩
    exact ⟨hg,.comp rj rg⟩

/-- Identify an embedded algebra with the range of its embedding. -/
noncomputable def fromRange {i : X → Y} {cl} (b : Y.sub (Set.range i) cl) : X := b.property.choose

theorem fromRange_spec {i : X → Y} {cl} (b : Y.sub (Set.range i) cl) : i (fromRange b) = b.val :=
  b.property.choose_spec

theorem fromRange_admissible {i : X → Y} (hom : Hom X Y i) (inj : Function.Injective i) {cl} :
    Admissible (fromRange (i := i) (cl := cl)) := by
  apply Admissible.onto
  · intro s x; apply inj
    rw [fromRange_spec (i := i),hom]
    apply congrArg Y.op
    funext k; exact (fromRange_spec (x k)).symm
  · intro a; exact ⟨⟨i a,a,rfl⟩,inj (fromRange_spec _)⟩

/-- Base change of one typed embedding along an admissible map. The last
clause states the pullback property on elements, including the given lifts. -/
theorem pullback_step {f : X → Y} (hf : Admissible f) {i : Z → Y} (hi : Hom Z Y i)
    (inj : Function.Injective i) {K : StrategyKind (m+2)} (typed : Block K Y (Set.range i))
    (hit : ∃ x z, f x = i z) :
    ∃ (P : StrategyCarrier m) (j : P → X) (g : P → Z),
      Hom P X j ∧ Function.Injective j ∧ Block K X (Set.range j) ∧ Admissible g ∧
      (∀ a, f (j a) = i (g a)) ∧ ∀ x z, f x = i z → ∃ a, j a = x ∧ g a = z := by
  obtain ⟨x,z,e⟩ := hit
  obtain ⟨h,good⟩ := hf.restrict typed ⟨x,z,e.symm⟩
  let P := X.sub (f ⁻¹' Set.range i) (K.closed X.special.1.2.1 h)
  let g (p : P) := fromRange (i := i) (cl := K.closed Y.special.1.2.1 typed) (restrictMap p)
  have comm (p : P) : i (g p) = f p.val := fromRange_spec _
  refine ⟨P,Subtype.val,g,fun _ _ => rfl,Subtype.val_injective,?_,
    .comp (fromRange_admissible hi inj) good,fun p => (comm p).symm,?_⟩
  · rwa [Subtype.range_coe]
  · intro b a e
    let p : P := ⟨b,a,e.symm⟩
    exact ⟨p,rfl,inj ((comm p).trans e)⟩

end ZhukCSP.StrategyCarrier
