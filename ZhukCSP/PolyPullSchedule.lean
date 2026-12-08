import ZhukCSP.PolyBitSchedule
import ZhukCSP.PolyPullbackEquation

namespace ZhukCSP.PolyMeter

open PolyLaws PolyLaws.Parameters PolyCoordinate Gaussian Search

/-- There is at most one new original-coordinate row per position visited
by a component sweep, including for arbitrary sequences of oracle answers. -/
theorem sweep_row_count {p N : Nat} [Fact p.Prime] (q : Oracle p N) (rs : List (Row (ZMod p) N))
    (hit : learnAll q = some rs) : rs.length ≤ N := by
  have count (xs : List (Fin N)) (s : Sweep p N) :
      (xs.foldl (advance q) s).rows.length ≤ s.rows.length + xs.length := by
    induction xs generalizing s with
    | nil => simp
    | cons j js ih =>
      have one : (advance q s j).rows.length ≤ s.rows.length+1 := by
        cases e : missAt (q (insert j s.free)) <;> simp [advance,e]
      exact (ih (advance q s j)).trans (by simp only [List.length_cons]; omega)
  unfold learnAll at hit; split at hit
  · cases hit
    simpa using count (List.finRange N) ⟨∅,[]⟩
  · contradiction

variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

/-- An inner iteration reads one output coordinate and one dense row cell,
multiplies, adds and advances. The final subtraction stores a coefficient. -/
def pullBits (W : Nat) (L : Layout P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i)) :=
  (pullMachine r (L.sample i) (Kernel.coordinatePrice W+8*Schedule.word.bits W) (4*Schedule.word.bits W)).2

def componentPullBits (W : Nat) (L : Layout P) (tests : ∀ i, Oracle (P.p i) (L.width i)) :=
  ∑ i : Fin P.blocks, (((learnAll (tests i)).getD []).map (pullBits W L i)).sum

theorem componentPullBits_le (W : Nat) (room : 32 ≤ W) (L : Layout P)
    (blocks : P.blocks ≤ W) (dims : ∀ i, P.dim i ≤ W) (width : ∀ i, L.width i ≤ W)
    (tests : ∀ i, Oracle (P.p i) (L.width i)) :
    componentPullBits W L tests ≤ Kernel.components.schedule.bits W := by
  let c := Kernel.coordinatePrice W
  have word : Schedule.word.bits W ≤ c := Kernel.coordinate_word (by omega)
  have cost i (r : Row (ZMod (P.p i)) (L.width i)) : pullBits W L i r ≤ 26*W^2*c := by
    rw [pullBits,pullMachine_bits]
    have a := width i
    have b := dims i
    have small : 4*Schedule.word.bits W ≤ 4*W*c :=
      (Nat.mul_le_mul_left 4 word).trans (by have := Nat.le_mul_of_pos_left c (by omega : 0 < W); nlinarith)
    calc
      _ ≤ (2*W)*(W*(9*c)+4*W*c) :=
        Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.mul_le_mul a (by change c+8*_ ≤ _; omega)) small)
      _ = _ := by ring
  have byBlock i : (((learnAll (tests i)).getD []).map (pullBits W L i)).sum ≤ W*(26*W^2*c) := by
    cases e : learnAll (tests i) with
    | none => simp
    | some rs =>
      have budget (ys : List (Row (ZMod (P.p i)) (L.width i))) :
          (ys.map (pullBits W L i)).sum ≤ ys.length*(26*W^2*c) := by
        induction ys with
        | nil => simp
        | cons r ys ih => simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (ys.length*_)] using Nat.add_le_add (cost i r) ih
      exact (budget rs).trans (Nat.mul_le_mul_right _ ((sweep_row_count _ _ e).trans (width i)))
  have total := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin P.blocks))) => byBlock i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  calc
    _ ≤ P.blocks*(W*(26*W^2*c)) := total
    _ ≤ W*(W*(26*W^2*c)) := Nat.mul_le_mul_right _ blocks
    _ = 26*(W^4*c) := by ring
    _ ≤ W*(W^4*c) := Nat.mul_le_mul_right _ (by omega)
    _ = W^5*c := by ring
    _ ≤ _ := Kernel.component_coordinate_budget W

theorem pull_extent (C : PolyPreprocess.Catalog d) (k n m) : 32 ≤ extent C k n m := by
  let rows := (d+2)^(k+2)
  have powers : 4 ≤ rows := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ k+2 by omega)).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ d+2) _)
  have many : 16 ≤ rows^(C.excessArity+2) :=
    (Nat.pow_le_pow_left powers 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold extent tableScale
  apply (Nat.le_mul_of_pos_right _ (by omega : 0 < n+m+1)).trans'
  change 32 ≤ (scale d k+1)*(_+rows+_+rows^(C.excessArity+2)+4)
  have a : 2 ≤ scale d k+1 := by unfold scale; omega
  exact (show 32 = 2*16 by decide) ▸ Nat.mul_le_mul a (by omega)

/-- For the nonlinked branch, charge the rows actually returned by its
component learner on the current weakened network. -/
theorem component_rows_paid (C : PolyPreprocess.Catalog d) (qs W : Input n d) (s : PolySolve.ParameterState C.apply D)
    (g : Geometry (frameSize n qs.length d k) s) (sub : PolyIrreducibility.Subsolver n d) (u : Fin n) :
    let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
    let extentNow := extent C k n qs.length
    let ans := findMixed s.layout.scalar sub W D u
    (∑ i, (((ans.2 i).getD []).map (pullBits extentNow s.layout i)).sum) ≤ Kernel.components.schedule.bits extentNow := by
  let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
  have size : frameSize n qs.length d k ≤ extent C k n qs.length := by
    apply Nat.mul_le_mul_right
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  exact componentPullBits_le _ (pull_extent ..) _ (g.blocks.trans size)
    (fun i => (Finset.single_le_sum (f := s.params.dim) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (g.dimension.trans size))
    (fun i => (g.width i).trans size)
    (fun i mask y => PolyCheckTuple.check sub W D (selectMask (s.layout.scalar i) mask y) u)

end ZhukCSP.PolyMeter
