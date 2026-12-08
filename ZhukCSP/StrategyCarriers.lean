import ZhukCSP.MixedStrategyIntersection

namespace ZhukCSP

/-- Finite one-operation algebras of a common special WNU arity. -/
structure StrategyCarrier (m : Nat) where
  carrier : Type
  finite : Fintype carrier
  op : Op carrier (m+2)
  special : SpecialWNU op

namespace StrategyCarrier

instance : CoeSort (StrategyCarrier m) Type := ⟨carrier⟩
instance (X : StrategyCarrier m) : Fintype X := X.finite

variable {X Y Z : StrategyCarrier m}

abbrev Hom (X Y : StrategyCarrier m) (f : X → Y) := AlgHom (singleAlg X.op) (singleAlg Y.op) f

theorem hom_comp {f : X → Y} {g : Y → Z} (hg : Hom Y Z g) (hf : Hom X Y f) : Hom X Z (g ∘ f) :=
  fun s x => (congrArg g (hf s x)).trans (hg s _)

noncomputable abbrev sub (X : StrategyCarrier m) (U : Set X) (cl : IsSubuniverse (singleAlg X.op) U) :
    StrategyCarrier m := ⟨U,Fintype.ofFinite _,subOp cl,special_wnu_subOp X.special cl⟩

abbrev prod (X Y : StrategyCarrier m) : StrategyCarrier m :=
  ⟨X × Y,inferInstance,prodOp X.op Y.op,special_wnu_prod X.special Y.special⟩

abbrev Block (K : StrategyKind (m+2)) (X : StrategyCarrier m) (U : Set X) := K.Block X.op U

/-- A composite of algebra maps whose elementary factors are surjective
or have one-of-four range. The order of these factors matters when taking
a restriction and then projecting a compatible relation. -/
inductive Admissible : {X Y : StrategyCarrier m} → (X → Y) → Prop
  | onto {X Y : StrategyCarrier m} {f : X → Y} (hom : Hom X Y f) (sur : Function.Surjective f) : Admissible f
  | block {X Y : StrategyCarrier m} {f : X → Y} (hom : Hom X Y f) {K : StrategyKind (m+2)} (rangeBlock : Block K Y (Set.range f)) : Admissible f
  | comp {X Y Z : StrategyCarrier m} {f : X → Y} {g : Y → Z} (hg : Admissible g) (hf : Admissible f) : Admissible (g ∘ f)

theorem Admissible.hom {f : X → Y} (h : Admissible f) : Hom X Y f := by
  induction h with
  | onto hf _ | block hf _ => exact hf
  | comp _ _ hg hf => exact hom_comp hg hf

theorem admissible_id (X : StrategyCarrier m) : Admissible (id : X → X) :=
  .onto (fun _ _ => rfl) Function.surjective_id

theorem sub_val_admissible {K} {U : Set X} (typed : Block K X U) {cl} :
    Admissible (X := X.sub U cl) (Y := X) Subtype.val := by
  apply Admissible.block (K := K) (fun _ _ => rfl)
  rwa [Subtype.range_coe]

/-- Restrict a map to the inverse image of a block. -/
def restrictMap {f : X → Y} {U : Set Y} {cu cx}
    (x : X.sub (f ⁻¹' U) cx) : Y.sub U cu := ⟨f x.val,x.property⟩

theorem restrictMap_hom {f : X → Y} (hom : Hom X Y f) {U : Set Y} {cu cx} :
    Hom (X.sub (f ⁻¹' U) cx) (Y.sub U cu) (restrictMap (f := f)) :=
  fun s x => Subtype.ext (hom s (fun i => (x i).val))

theorem restrictMap_range {f : X → Y} {U : Set Y} {cu cx} :
    Set.range (restrictMap (f := f) (cu := cu) (cx := cx)) =
      (Subtype.val : Y.sub U cu → Y) ⁻¹' Set.range f := by
  ext y
  exact ⟨fun ⟨x,e⟩ => ⟨x.val,congrArg Subtype.val e⟩,fun ⟨x,e⟩ =>
    ⟨⟨x,(congrArg (· ∈ U) e).mpr y.property⟩,Subtype.ext e⟩⟩

end StrategyCarrier
end ZhukCSP
