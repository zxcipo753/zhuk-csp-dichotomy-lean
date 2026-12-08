import ZhukCSP.PolyPaidRegular

namespace ZhukCSP.PolyMeter

open Program Search PolyLaws PolySolve PolyWeakening
variable {w : Op (Fin d) (a+2)} {D : State n d}

/-- A deletion pass scans the current candidates. Each visit includes
testing minimality and the at-most dimension-plus-one fibre queries
whose arguments must be constructed for that candidate. -/
def paidPrune (P : Parameters w D) {qs : Input n d} (width : Nat) :
    Nat → Finset (Clause qs) → NetworkProgram n d (Finset (Clause qs))
  | 0,M => pure M
  | h+1,M => do
    let N ← billed ((M.card+1)*Kernel.deletion.schedule.bits width) (fun _ => eraseOne P M)
    if N ⊂ M then paidPrune P width h N else return M

theorem prune_erase (P : Parameters w D) {qs : Input n d} (width fuel) (M : Finset (Clause qs)) :
    (paidPrune P width fuel M).erase = (prunePool P fuel M).erase := by
  induction fuel generalizing M with
  | zero => rfl
  | succ j ih =>
    simp only [paidPrune,prunePool,erase_bind,erase_billed]
    congr 1; funext N; split <;> first | rfl | apply ih

theorem prune_within (P : Parameters w D) {qs : Input n d} (width fuel) (M : Finset (Clause qs)) (cap : M.card ≤ K) :
    Within (fuel*((K+1)*Kernel.deletion.schedule.bits width)) (paidPrune P width fuel M) := by
  induction fuel generalizing M with
  | zero => constructor
  | succ h ih =>
    simp only [paidPrune,Nat.succ_mul h,Nat.add_comm (h*_)]
    apply Within.bind
    · apply within_billed _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right cap 1))
      exact (eraseOne_fits (ok := fun _ => True) P M (fun _ _ _ => trivial)).within
    · intro N; split
      next sub => exact ih N ((Finset.card_le_card sub.subset).trans cap)
      next => constructor

theorem poolAllowance (C : PolyPreprocess.Catalog d) (qs : Input n d) (D : State n d) (h : ArityBound k qs)
    (P : Parameters C.apply D) :
    let I := pool C.apply D qs
    let width := extent C k n qs.length
    Within (allowance C k n qs.length) (paidPrune P width (I.card+1) I) := by
  intro I width
  have cap := (pool_bound C.apply D qs h).trans (frame_bounds n qs.length d k).2.2.1
  have capW : I.card ≤ width := cap.trans (by
    apply Nat.mul_le_mul_right; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)))
  have pos := extent_pos C k n qs.length
  have slots : I.card+1 ≤ 2*width := by change 1 ≤ width at pos; omega
  have price : Kernel.deletion.schedule.bits width ≤ 8192*width^20 :=
    (Kernel.deletion.schedule.polynomial pos).trans (Nat.mul_le_mul Kernel.deletion_bounds.2
      (Nat.pow_le_pow_right pos Kernel.deletion_bounds.1))
  apply (prune_within P width _ I (Nat.le_refl _)).mono
  calc
    _ ≤ (2*width)*((2*width)*(8192*width^20)) := Nat.mul_le_mul slots (Nat.mul_le_mul slots price)
    _ = 32768*width^22 := by ring
    _ ≤ Kernel.weight*width^24 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
    _ ≤ allowance C k n qs.length := by
      dsimp only [width,extent,allowance,stageRate]
      rw [mul_pow,← Nat.mul_assoc]
      gcongr; omega

end ZhukCSP.PolyMeter
