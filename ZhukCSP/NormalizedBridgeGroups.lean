import ZhukCSP.BridgeBinaryTranslations
import ZhukCSP.LatinAffine

namespace ZhukCSP.Simplified

/-- An Abelian group law on the given carrier in which the bridge is the
ordinary difference relation. The group and the original special operation
share the same underlying elements. -/
structure BridgeGroupChart (A : Type) (R : A → A → A → A → Prop) where
  group : AddCommGroup A
  difference : let _ := group; ∀ a b c d, R a b c d ↔ a-b = c-d

/-- The normalized full-support form of Lemma 84. Two-coordinate
translations make each three-coordinate fibre single-valued. They thereby
give a compatible loop, and the special WNU yields the interchange law. -/
theorem normalized_bridge_group {A : Type} [Fintype A] [Nonempty A] {w : Op A n}
    (hw : SpecialWNU w) {E : A → A → Prop} (F : DiagonalBridge w E) (full : ∀ a b, E a b) :
    Nonempty (BridgeGroupChart A F.rel) := by
  classical
  let z := Classical.choice (inferInstance : Nonempty A)
  obtain ⟨q,left,right,bijR,bijL,combine⟩ := full_bridge_binary_translations hw F full z
  have unique {a b c d e : A} (r : F.rel a b c d) (s : F.rel a b e d) : c=e := by
    obtain ⟨u,hu⟩ := (bijR a).2 b
    have same : q a u = q b z := hu.trans (right b).symm
    have guard := F.identical (full u z)
    exact (bijL u).1 (((F.detects (combine r guard)).mp same).trans ((F.detects (combine s guard)).mp same).symm)
  have graph (a b : A) : F.rel a z (q a b) b := by
    simpa only [left,right] using combine (F.identical (full a z)) (F.diag z b)
  have hom (x y : Tuple A n) : w (fun i => q (x i) (y i)) = q (w x) (w y) := by
    apply unique (b := z) (d := w y) (s := graph (w x) (w y))
    simpa only [hw.1.2.1 z] using F.closed x (fun _ => z) (fun i => q (x i) (y i)) y (fun i => graph _ _)
  have med := medial_of_special_loop hw z q left right hom
  let _ : Zero A := ⟨z⟩
  let _ : Add A := ⟨q⟩
  let _ : Neg A := ⟨fun a => ((bijL a).2 z).choose⟩
  let grp : AddCommGroup A := {
    add_assoc := fun a b c => (show q (q a b) c = q a (q b c) by simpa only [left,right] using med a b z c)
    zero_add := left, add_zero := right
    add_comm := fun a b => (show q a b = q b a by simpa only [left,right] using med z a b z)
    neg_add_cancel := fun a => ((bijL a).2 z).choose_spec
    nsmul := nsmulRec, zsmul := zsmulRec }
  let _ := grp
  have add {a b c d i j k l : A} (r : F.rel a b c d) (s : F.rel i j k l) :
      F.rel (a+i) (b+j) (c+k) (d+l) := combine r s
  refine ⟨⟨grp,fun a b c d => ?_⟩⟩
  constructor
  · intro r
    have origin : F.rel (a-b) 0 (c-d) 0 := by simpa only [sub_eq_add_neg,add_neg_cancel] using add r (F.diag (-b) (-d))
    have neg := F.identical (full (-(a-b)) 0)
    have zero : F.rel 0 0 ((c-d)-(a-b)) 0 := by simpa only [sub_eq_add_neg,add_neg_cancel,zero_add] using add origin neg
    exact (sub_eq_zero.mp ((F.detects zero).mp rfl)).symm
  · intro eqn
    have origin : F.rel (a-b) 0 (c-d) 0 := eqn ▸ F.identical (full (a-b) 0)
    simpa only [sub_add_cancel,zero_add] using add origin (F.diag b d)

end ZhukCSP.Simplified

