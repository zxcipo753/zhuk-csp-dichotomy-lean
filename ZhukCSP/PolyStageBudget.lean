import ZhukCSP.PolyProjectionCost
import ZhukCSP.PolyIntrinsicQueries
import ZhukCSP.PolyRootSearchCost

namespace ZhukCSP.PolyMeter

open Search Program PolyWeakening

def stageRate (C : PolyPreprocess.Catalog d) (k : Nat) :=
  Kernel.weight*(tableScale C k)^24 + cycleRate d k*(expansion d k)^14 + chartRate d k*(expansion d k)^5 +
    floodRate d k*(expansion d k)^16

def allowance (C : PolyPreprocess.Catalog d) (k n m : Nat) := stageRate C k*(n+m+1)^24

theorem instruction_le (C : PolyPreprocess.Catalog d) (k n m) (op : Kernel) :
    op.schedule.bits (extent C k n m) ≤ allowance C k n m := by
  apply (op.price_bound (extent_pos C k n m)).trans
  unfold extent allowance stageRate
  rw [mul_pow,← Nat.mul_assoc]
  gcongr; omega

theorem cycle_le (C : PolyPreprocess.Catalog d) (m) (qs : Input n d) (D : State n d)
    (ok : allowed n d k m (qs,D)) :
    cycleRate d k*(n+qs.length+1)^14 ≤ allowance C k n m := by
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_size ok) 14)).trans
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold stageRate; omega) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))

theorem chart_le (C : PolyPreprocess.Catalog d) (m) (qs : Input n d) (D : State n d)
    (ok : allowed n d k m (qs,D)) : (residueCheck qs D).2 ≤ allowance C k n m := by
  apply (residue_cost qs D ok.1).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_size ok) 5)).trans
  rw [mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold stageRate; omega) (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))

theorem root_le (C : PolyPreprocess.Catalog d) (m) (qs : Input n d) (D : State n d)
    (ok : allowed n d k m (qs,D)) :
    (rootSearch qs D k).2 + Kernel.graph.schedule.bits (extent C k n m) ≤ allowance C k n m := by
  let S := n+m+1
  let G := expansion d k
  have a : (rootSearch qs D k).2 ≤ (floodRate d k*G^16)*S^24 := by
    apply (rootSearch_bits qs D ok.1).trans
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_size ok) 16)).trans
    rw [mul_pow,← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide : 16 ≤ 24))
  have b := Kernel.price_bound .graph (extent_pos C k n m)
  rw [extent,mul_pow,← Nat.mul_assoc] at b
  apply (Nat.add_le_add a b).trans
  change _ + (Kernel.weight*(tableScale C k)^24)*S^24 ≤ stageRate C k*S^24
  rw [← Nat.add_mul]; apply Nat.mul_le_mul_right
  dsimp only [stageRate,G]; omega

theorem projection_within (C : PolyPreprocess.Catalog d) (m) (qs : Input n d) (D : State n d)
    (ok : allowed n d k m (qs,D)) : Within (2*allowance C k n m) (measuredProjection qs k (extent C k n m) D) := by
  apply within_billed
  · have a := (matrix_cost qs D ok.1).trans (cycle_le C m qs D ok)
    have b := instruction_le C k n m .projection
    omega
  · exact filter_local D _

end ZhukCSP.PolyMeter
