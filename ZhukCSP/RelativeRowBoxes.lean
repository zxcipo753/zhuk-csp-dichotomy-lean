import ZhukCSP.RectangularMultiRestrictions
import ZhukCSP.MultiStrongBoxes
import ZhukCSP.ThreeCopyPartitions

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] [Nonempty I] {Y : I → StrategyCarrier m} {R : Set ((i : I) → Y i)}
    [∀ i, Nonempty (Y i)]

noncomputable abbrev rowAlgebra (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R) : StrategyCarrier m :=
  ⟨R,Fintype.ofFinite _,subOp cl,special_wnu_subOp (special_wnu_pi (fun i => (Y i).special)) cl⟩

/-- Restrict the coordinates on one side of a cut in the algebra of actual
rows. Outside the cut all coordinates are unconstrained. -/
theorem row_side_box (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (B C : ∀ i, Subalg (Y i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) {t} (st : ∀ i, MultiStep t (C i) (B i))
    (L : Set I) (hit : ∃ x ∈ R, ∀ i ∈ L, x i ∈ (C i).elts) :
    let W := rowAlgebra cl
    ∃ (n : Nonempty W) (P U : Subalg W), @Strong m W P (@Subalg.full m W n) ∧ MultiStep t U P ∧
      (∀ x : W, x ∈ P.elts ↔ ∀ i ∈ L, x.val i ∈ (B i).elts) ∧
      ∀ x : W, x ∈ U.elts ↔ ∀ i ∈ L, x.val i ∈ (C i).elts := by
  classical
  intro W
  obtain ⟨z,rz,cz⟩ := hit
  let _ : Nonempty W := ⟨⟨z,rz⟩⟩
  let ev (i : L) (x : W) := x.val i.val
  have h (i : L) : W.Hom (Y i.val) (ev i) := fun _ _ => rfl
  have onto (i : L) : Function.Surjective (ev i) := fun y => by
    obtain ⟨x,rx,eqn⟩ := sub i.val y; exact ⟨⟨x,rx⟩,eqn⟩
  have hit' : ∃ x : W, ∀ i : L, ev i x ∈ (C i.val).elts := ⟨⟨z,rz⟩,fun i => cz i.val i.property⟩
  obtain ⟨old,root,multi⟩ := subdirect_multi_box h onto (fun i => base i.val) (fun i => st i.val) hit'
  exact ⟨inferInstance,_,_,root,multi,fun x => ⟨fun p i hi => p ⟨i,hi⟩,fun p j => p j.val j.property⟩,
    fun x => ⟨fun p i hi => p ⟨i,hi⟩,fun p j => p j.val j.property⟩⟩

omit [∀ i, Nonempty (Y i)] in
/-- Both factors are copies of the entire original row algebra. Splicing
reads only the selected coordinates from each copy. This gives a subdirect
relation for every cut, including the empty cut. -/
theorem splice_relation_subdirect (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R) (L : Set I) :
    let W := rowAlgebra cl
    let S (x y : W) := spliceTuple L x.val y.val ∈ R
    Compatible (algebra W) (algebra W) S ∧ Subdirect S := by
  classical
  intro W S
  have self (x : W) : S x x := by
    have eqn : spliceTuple L x.val x.val = x.val := funext fun i => by simp [spliceTuple]
    exact (congrArg (· ∈ R) eqn).mpr x.property
  refine ⟨?_,⟨fun x => ⟨x,self x⟩,fun x => ⟨x,self x⟩⟩⟩
  intro s x y h
  have eqn : spliceTuple L ((algebra W).op s x).val ((algebra W).op s y).val =
      piOp (fun i => (Y i).op) (fun j => spliceTuple L (x j).val (y j).val) := by
    funext i; by_cases hi : i ∈ L <;> simp [spliceTuple,hi,piOp,algebra,W,rowAlgebra,singleAlg,subOp] <;> rfl
  exact (congrArg (· ∈ R) eqn).mpr (cl s _ h)

end ZhukCSP.Simplified

