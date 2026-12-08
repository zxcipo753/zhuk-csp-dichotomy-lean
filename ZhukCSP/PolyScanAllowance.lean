import ZhukCSP.PolyScanBounds
import ZhukCSP.PolyPaidLinear

namespace ZhukCSP.PolyMeter

open Search PolyWeakening PolyBitScans

theorem setup_scans (C : PolyPreprocess.Catalog d) (qs : Input n d) (D E : State n d) (ar : ArityBound k qs) :
    (sameDomain E D).2 + (live qs D).2 + (tiny D).2 ≤ allowance C k n qs.length := by
  let W := extent C k n qs.length
  let T := tableScale C k
  let S := n+qs.length+1
  have positive : 1 ≤ W := extent_pos ..
  have f := frame_bounds n qs.length d k
  have frame : frameSize n qs.length d k ≤ W := frame_le_extent ..
  have de := ((domain_slots D).trans f.1).trans frame
  have ee := ((domain_slots E).trans f.1).trans frame
  have hd : d ≤ W := (Nat.le_succ d).trans (f.2.1.trans frame)
  have coef : 1 ≤ T := by unfold T tableScale; exact Nat.mul_pos (Nat.zero_lt_succ _) (by omega)
  have size : S ≤ W := Nat.le_mul_of_pos_left _ coef
  have hn : n ≤ W := (by dsimp [S]; omega : n ≤ S).trans size
  have hm : qs.length ≤ W := (by dsimp [S]; omega : qs.length ≤ S).trans size
  have inside : (k ≤ T) ∧ (d+2)^(k+2) ≤ T := by
    unfold T tableScale
    constructor <;> apply (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans' <;> omega
  have tw : T ≤ W := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have row (q : Table (Fin n) (Fin d)) (mem : q ∈ qs) : q.arity ≤ W ∧ q.rows.card ≤ W := by
    refine ⟨(ar _ mem).trans (inside.1.trans tw),(row_bound _ (ar _ mem)).trans ?_⟩
    apply (inside.2.trans tw).trans'
    exact (Nat.pow_le_pow_left (Nat.le_succ _) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have a := same_budget E D ee de hn hd
  have b := live_budget D qs de hn hd hm row
  have c := tiny_budget D de hn hd
  have p : (W+1)^3 ≤ (W+1)^5 := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide)
  have q := Nat.pow_le_pow_left (show W+1 ≤ 2*W by omega) 5
  rw [mul_pow] at q
  have t : W^5 ≤ W^24 := Nat.pow_le_pow_right positive (by decide)
  apply (show _ ≤ Kernel.weight*W^24 by dsimp only [Kernel.weight]; omega).trans
  dsimp only [W,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega

end ZhukCSP.PolyMeter
