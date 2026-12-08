import ZhukCSP.RowColumnKernels
import ZhukCSP.ConstraintCovers

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {Y : I → StrategyCarrier m}
    {R : Set ((j : I) → Y j)} (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)

def rowPairWeakening (R : Set ((j : I) → Y j)) (i : I) (H : R → R → Prop) : Set ((j : I) → Y j) :=
  {z | ∃ x y, H x y ∧ (∀ j, j ≠ i → x.val j = z j) ∧ y.val i = z i}

omit [DecidableEq I] in
theorem row_pair_weakening_closed {H : R → R → Prop} (h : Compatible (algebra (rowAlgebra cl)) (algebra (rowAlgebra cl)) H)
    (i : I) : IsSubuniverse (singleAlg (piOp fun j => (Y j).op)) (rowPairWeakening R i H) := by
  intro s z hz; choose x y edges tails cols using hz
  exact ⟨(rowAlgebra cl).op x,(rowAlgebra cl).op y,h s x y edges,
    fun j ne => congrArg (Y j).op (funext fun l => tails l j ne),congrArg (Y i).op (funext cols)⟩

omit [Fintype I] [Nonempty I] in
theorem row_pair_weakening_strict (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) (rect : cornerExtension {i} R = R)
    {H : R → R → Prop} (diag : ∀ x, H x x) (off : ∃ x y, H x y ∧ ¬ (rowColumnKernel cl sub i rect).r (x.val i) (y.val i)) :
    R ⊂ rowPairWeakening R i H := by
  obtain ⟨x,y,xy,ne⟩ := off
  refine Set.ssubset_iff_exists.mpr ⟨fun z rz => ⟨⟨z,rz⟩,⟨z,rz⟩,diag _,fun _ _ => rfl,rfl⟩,
    Function.update x.val i (y.val i),⟨x,y,xy,fun j hj => (Function.update_of_ne hj ..).symm,
      (Function.update_self i (y.val i) x.val).symm⟩,?_⟩
  exact fun rz => ne ((column_kernel_update cl sub i rect x.property _).mpr rz)

/-- At a crucial missing tuple, one pair of actual rows lies in every strict
stable extension of the pulled-back incidence. The first row has the prescribed
tail and the second has the prescribed column. -/
theorem crucial_column_star_pair (sub : ∀ i y, ∃ x ∈ R, x i = y) (i : I) (rect : cornerExtension {i} R = R)
    {z} (key : z ∈ relationCover (singleAlg (piOp fun j => (Y j).op)) R) (miss : z ∉ R)
    (essential : ∃ x ∈ R, ∃ a, Function.update x i a ∉ R) :
    let W := rowAlgebra cl
    let ev : W → Y i := fun x => x.val i
    let hom : W.Hom (Y i) ev := fun _ _ => rfl
    let θ := (rowColumnKernel cl sub i rect).pull hom
    ∃ x y : W, (∀ j, j ≠ i → x.val j = z j) ∧ y.val i = z i ∧ congruenceStar θ x y ∧ ¬ θ.r x y := by
  intro W ev hom θ
  obtain ⟨a,ra,b,bad⟩ := essential
  obtain ⟨d,rd,db⟩ := sub i b
  have ne : ¬ θ.r (⟨a,ra⟩ : W) ⟨d,rd⟩ := fun eqn => bad ((column_kernel_update cl sub i rect ra b).mp (db ▸ eqn))
  have top := row_pair_weakening_strict cl sub i rect (H := fun _ _ => True) (fun _ => trivial)
    ⟨⟨a,ra⟩,⟨d,rd⟩,trivial,ne⟩
  obtain ⟨x,y,_,tail,col⟩ := key _ (row_pair_weakening_closed cl (fun _ _ _ _ => trivial) i) top
  refine ⟨x,y,tail,col,?_,?_⟩
  · intro H e
    obtain ⟨a,b,ab,atZ,bz⟩ := key _ (row_pair_weakening_closed cl e.closed i)
      (row_pair_weakening_strict cl sub i rect (fun x => e.contains x x (θ.refl x)) e.strict)
    apply e.stable (b' := y) (a' := x) _ _ ab
    · exact same_tail_column_kernel cl sub i rect a.property x.property (fun j n => (atZ j n).trans (tail j n).symm)
    · change (rowColumnKernel cl sub i rect).r (b.val i) (y.val i)
      rw [bz,col]
  · intro eqn
    have upd := (column_kernel_update cl sub i rect x.property (y.val i)).mp eqn
    have same : Function.update x.val i (y.val i) = z := by
      funext j; by_cases h : j=i
      · subst j; simpa using col
      · simpa [Function.update_of_ne h] using tail j h
    exact miss (same ▸ upd)

end ZhukCSP.Simplified

