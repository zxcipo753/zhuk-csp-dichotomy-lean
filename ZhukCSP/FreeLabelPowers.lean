import ZhukCSP.SimpleFactorTraces
import ZhukCSP.LinkedFreeRelations

namespace ZhukCSP.Simplified

noncomputable abbrev labelPower (Q : StrategyCarrier m) (I : Type) [Fintype I] [Nonempty I] : StrategyCarrier m :=
  ⟨I → Q, Fintype.ofFinite _, piOp (fun _ => Q.op), special_wnu_pi (fun _ => Q.special)⟩

/-- Lemma 67 for finite powers. A nonempty central set contains each coordinate line
through each of its points, since freezing the remaining entries is a homomorphism. -/
theorem free_label_power {Q : StrategyCarrier m} (free : BACFree Q) (I : Type) [Fintype I] [Nonempty I] :
    BACFree (labelPower Q I) := by
  classical
  refine ⟨binaryFree_pi (fun _ => Q.special.1.2.1) (fun _ => free.1),?_⟩
  intro U cen ne
  have changeOne (a : I → Q) (ha : a ∈ U) (i : I) (b : Q) : Function.update a i b ∈ U := by
    let f : Q → I → Q := Function.update a i
    have hom : Q.Hom (labelPower Q I) f := by
      intro s z; funext j; by_cases e : j = i
      · subst j; simp [f,singleAlg,piOp,Function.comp_def]
      · simp [f,singleAlg,piOp,Function.comp_def,Function.update_of_ne e]
        exact (Q.special.1.2.1 _).symm
    have hit : (f ⁻¹' U).Nonempty := ⟨a i,by simpa [f] using ha⟩
    exact Set.eq_univ_iff_forall.mp (free.2 _ (central_preimage hom cen) hit) b
  apply Set.eq_univ_iff_forall.mpr
  intro x
  have patch (s : Finset I) : ∃ a ∈ U, ∀ i ∈ s, a i = x i := by
    induction s using Finset.induction_on with
    | empty => obtain ⟨a,ha⟩ := ne; exact ⟨a,ha,by simp⟩
    | insert i s _ ih =>
      obtain ⟨a,ha,h⟩ := ih
      refine ⟨_,changeOne a ha i (x i),?_⟩
      intro j hj; by_cases e : j = i
      · subst j; simp
      · rw [Function.update_of_ne e]; exact h j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨a,ha,h⟩ := patch Finset.univ
  exact (funext (fun i => h i (Finset.mem_univ _))) ▸ ha

/-- A single BA or central predicate can be imposed at any finite number of
coordinates of a witness algebra whose image is free. -/
theorem free_box_onto {W P Q : StrategyCarrier m} {I : Type} [Fintype I] [Nonempty I] {f : W → Q}
    {g : I → W → P} (hom : W.Hom Q f) (onto : Function.Surjective f)
    (coord : ∀ i, W.Hom P (g i)) (free : BACFree Q) {U : Set P}
    (kind : BinaryAbsorbs (algebra P) U ∨ Central (algebra P) U)
    (hit : ∃ w, ∀ i, g i w ∈ U) (q : Q) : ∃ w, (∀ i, g i w ∈ U) ∧ f w = q := by
  let V : Set W := {w | ∀ i, g i w ∈ U}
  have live : V.Nonempty := hit
  suffices all : f '' V = Set.univ from Set.eq_univ_iff_forall.mp all q
  rcases kind with ⟨pos,sub,cl,amb,t,ab⟩ | cen
  · have b : BinaryBlock (algebra P) t U Set.univ :=
      ⟨by obtain ⟨w,hw⟩ := hit; exact ⟨_,hw (Classical.choice inferInstance)⟩,sub,cl,amb,ab⟩
    have boxed := binary_term_box coord (fun _ => b) hit
    exact free.1 _ (image_absorbs hom onto ⟨pos,boxed.subset,boxed.closed,boxed.ambient,t,boxed.absorbs⟩)
      (live.image f)
  · exact free.2 _ (central_projection (fun _ => W.special.1.2.1) coord (fun _ => cen) hom onto)
      (live.image f)

/-- A compatible subdirect relation with one complete column is full when the
left algebra is binary-absorption-free and the right algebra is center-free. -/
theorem full_of_column {Q P : StrategyCarrier m} [Nonempty Q] {R : Q → P → Prop}
    (left : BinaryFree (algebra Q)) (right : BACFree P) (cl : Compatible (algebra Q) (algebra P) R)
    (sd : Subdirect R) (hit : ∃ p, ∀ q, R q p) : ∀ q p, R q p := by
  let U : Set P := {p | ∀ q, R q p}
  have cen : IsCentral P.op U := ⟨P.special,Q,inferInstance,inferInstance,Q.op,(fun p q => R q p),
    Q.special,⟨sd.2,sd.1⟩,fun s x y h => cl s y x h,left,fun _ => Iff.rfl⟩
  exact fun q p => (Set.eq_univ_iff_forall.mp (right.relational U cen hit) p) q

end ZhukCSP.Simplified

