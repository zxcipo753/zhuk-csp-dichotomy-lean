import ZhukCSP.ExposedTowers
import ZhukCSP.ThreeCopyPartitions

namespace ZhukCSP.StrategyStage

variable {P V A : Type} {S : StrategyStage V A m} {R : Set (P → A)} {label : P → V}

abbrev OldSide (S : StrategyStage V A m) (R : Set (P → A)) (label : P → V) (L : Set P) :=
  Exposed S S R label L

def oldRow (L : Set P) {x : P → A} (h : x ∈ R) (fit : S.Fits label x) : OldSide S R label L :=
  ⟨fromTuple x fit,h,fun i _ => fit i⟩

/-- The binary relation on the two sides has an actual original row
agreeing with the left outer row on the cut and the right outer row off it. -/
def cutJoin (L : Set P) (x : OldSide S R label L) (y : OldSide S R label Lᶜ) :=
  ∃ z : OldSide S R label ∅, (∀ i ∈ L, z.val i = x.val i) ∧ ∀ i ∉ L, z.val i = y.val i

theorem cutJoin_closed [Fintype P] [Nonempty P] [Fintype A] (cl : S.ClosedAt label R) (L : Set P) :
    Compatible (singleAlg (exposedCarrier L cl (Inside.refl S)).op)
      (singleAlg (exposedCarrier Lᶜ cl (Inside.refl S)).op) (cutJoin L) := by
  intro s x y h
  choose z l r using h
  exact ⟨(exposedCarrier ∅ cl (Inside.refl S)).op z,
    fun i hi => congrArg (S.op _) (funext fun k => l k i hi),
    fun i hi => congrArg (S.op _) (funext fun k => r k i hi)⟩

theorem cutJoin_subdirect (L : Set P) : Subdirect (cutJoin (S := S) (R := R) (label := label) L) := by
  let copy {K : Set P} (x : OldSide S R label K) (J : Set P) : OldSide S R label J :=
    ⟨x.val,x.property.1,fun i _ => (x.val i).property⟩
  exact ⟨fun x => ⟨copy x _,copy x _,fun _ _ => rfl,fun _ _ => rfl⟩,
    fun y => ⟨copy y _,copy y _,fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem splice_fits (L : Set P) {x y : P → A} (hx : S.Fits label x) (hy : S.Fits label y) :
    S.Fits label (spliceTuple L x y) := by
  classical
  intro i; by_cases h : i ∈ L
  · simpa [spliceTuple,h] using hx i
  · simpa [spliceTuple,h] using hy i

/-- Read a three-row witness in the binary cut relation. The two outer
rows expose the coordinates of the missing tuple on their respective sides. -/
theorem cutJoin_corner (L : Set P) {a b : P → A} (fa : S.Fits label a) (fb : S.Fits label b)
    (h1 : spliceTuple L a b ∈ R) (h2 : b ∈ R) (h3 : spliceTuple L b a ∈ R) :
    ThreeCopy (cutJoin L) (oldRow L h1 (splice_fits L fa fb))
      (oldRow Lᶜ h3 (splice_fits L fb fa)) := by
  classical
  refine ⟨oldRow L h2 fb,oldRow Lᶜ h2 fb,⟨oldRow ∅ h1 (splice_fits L fa fb),fun _ _ => rfl,?_⟩,
    ⟨oldRow ∅ h2 fb,fun _ _ => rfl,fun _ _ => rfl⟩,
    ⟨oldRow ∅ h3 (splice_fits L fb fa),?_,fun _ _ => rfl⟩⟩
  · intro i hi; exact Subtype.ext (ite_eq_right hi : spliceTuple L a b i = b i)
  · intro i hi; exact Subtype.ext (ite_eq_left hi : spliceTuple L b a i = b i)

end ZhukCSP.StrategyStage
