import ZhukCSP.RelativeRowBoxes
import ZhukCSP.AffineCornerCompletion

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {R : Set ((i : I) → Y i)} {B C : ∀ i, Subalg (Y i)}

/-- Completing one corner in any partition preserves feasibility of a relative
MT box. The auxiliary binary relation lives on two copies of the row algebra. -/
theorem corner_meets_relative_multi (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    {t} (st : ∀ i, MultiStep t (C i) (B i)) (parent : ∃ x ∈ R, ∀ i, x i ∈ (B i).elts)
    (L : Set I) {z} (corner : z ∈ cornerExtension L R) (pins : ∀ i, z i ∈ (C i).elts) :
    ∃ x ∈ R, ∀ i, x i ∈ (C i).elts := by
  classical
  obtain ⟨v,first,middle,last⟩ := corner
  cases isEmpty_or_nonempty I with
  | inl empty => exact ⟨v,middle,fun i => isEmptyElim i⟩
  | inr live =>
    let W := rowAlgebra cl
    let a : W := ⟨spliceTuple L z v,first⟩
    let y : W := ⟨v,middle⟩
    let b : W := ⟨spliceTuple L v z,last⟩
    have ca (i) (hi : i ∈ L) : a.val i ∈ (C i).elts := by simpa [a,spliceTuple,hi] using pins i
    have cb (i) (hi : i ∈ Lᶜ) : b.val i ∈ (C i).elts := by
      change i ∉ L at hi; simpa [b,spliceTuple,hi] using pins i
    obtain ⟨n,P,U,pr,pu,pm,um⟩ := row_side_box cl sub B C base st L ⟨a.val,a.property,ca⟩
    let _ : Nonempty W := n
    obtain ⟨_,Q,V,qr,qv,qm,vm⟩ := row_side_box cl sub B C base st Lᶜ ⟨b.val,b.property,cb⟩
    let S (r s : W) := spliceTuple L r.val s.val ∈ R
    have self (w : W) : S w w := by
      have e : spliceTuple L w.val w.val = w.val := funext fun i => by simp [spliceTuple]
      exact (congrArg (· ∈ R) e).mpr w.property
    have left : S a y := by
      have e : spliceTuple L a.val y.val = a.val := by funext i; by_cases h : i ∈ L <;> simp [a,y,spliceTuple,h]
      exact (congrArg (· ∈ R) e).mpr a.property
    have right : S y b := by
      have e : spliceTuple L y.val b.val = b.val := by funext i; by_cases h : i ∈ L <;> simp [b,y,spliceTuple,h]
      exact (congrArg (· ∈ R) e).mpr b.property
    obtain ⟨w,rw,bw⟩ := parent
    let d : W := ⟨w,rw⟩
    obtain ⟨compat,sd⟩ := splice_relation_subdirect cl L
    have par : ∃ x ∈ P.elts, ∃ y ∈ Q.elts, S x y :=
      ⟨d,(pm d).mpr (fun i _ => bw i),d,(qm d).mpr (fun i _ => bw i),self d⟩
    have rect := rectHull_rectangular S (rectHull_of_row left) (rectHull_of_row (self y)) (rectHull_of_row right)
    obtain ⟨r,ur,s,vs,row⟩ := (rectangular_multi_box compat sd pr qr pu qv par).mp
      ⟨a,(um a).mpr ca,b,(vm b).mpr cb,rect⟩
    refine ⟨spliceTuple L r.val s.val,row,fun i => ?_⟩
    by_cases hi : i ∈ L
    · simpa [spliceTuple,hi] using (um r).mp ur i hi
    · simpa [spliceTuple,hi] using (vm s).mp vs i hi

/-- The parallelogram conclusion of Lemma 38 holds for every cut of a
crucial subdirect table on arbitrary mixed strong parents. -/
theorem crucial_row_all_cuts (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    {t} (st : ∀ i, MultiStep t (C i) (B i)) (parent : ∃ x ∈ R, ∀ i, x i ∈ (B i).elts)
    (miss : ¬ ∃ x ∈ R, ∀ i, x i ∈ (C i).elts)
    (crucial : ∀ U, IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) U →
      R ⊂ U → ∃ x ∈ U, ∀ i, x i ∈ (C i).elts) :
    ∀ L, cornerExtension L R = R := by
  classical
  intro L
  by_contra diff
  have strict : R ⊂ cornerExtension L R := lt_of_le_of_ne (cornerExtension_contains L R) (Ne.symm diff)
  have closed : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) (cornerExtension L R) := by
    rw [← cornerFormula_defines]
    exact CopyFormula.defines_closed _ cl
  obtain ⟨x,hx,pins⟩ := crucial _ closed strict
  exact miss (corner_meets_relative_multi cl sub base st parent L hx pins)

end ZhukCSP.Simplified

