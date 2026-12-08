import ZhukCSP.PolyFibreRequests

namespace ZhukCSP.PolyFieldTape

open Search PolyMeter PolyMeter.Program PolyLaws PolyLaws.Parameters PolyMixed PolyWeakening PolySolve
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}

/-- The critical pool recomputes a pin on the branch that asks for it. -/
def fibrePrune (c : Coordinates P) {qs : Input n d} (width : Nat) :
    Nat → Finset (Clause qs) → NetworkProgram n d (Finset (Clause qs))
  | 0,M => pure M
  | j+1,M => do
    let N ← charge ((M.card+1)*Kernel.deletion.schedule.bits width) fun _ => translate c.prepareQuery (queryDelete P M)
    if N ⊂ M then fibrePrune c width j N else return M

theorem fibrePrune_erase (c : Coordinates P) {qs : Input n d} (width fuel) (M : Finset (Clause qs)) :
    (fibrePrune c width fuel M).erase = (prunePool P fuel M).erase := by
  induction fuel generalizing M with
  | zero => rfl
  | succ j ih =>
    simp only [fibrePrune,prunePool,erase_bind,erase_charge,fibreDelete_erase]
    congr 1; funext N; split <;> first | rfl | apply ih

theorem fibrePrune_bits (c : Coordinates P) {qs : Input n d} (width fuel) (M : Finset (Clause qs))
    (count : M.card ≤ K) (bound : ∀ x, (c.pin x).2 ≤ cap) :
    Within (fuel*((K+1)*Kernel.deletion.schedule.bits width+K*(1+P.totalDim)*cap)) (fibrePrune c width fuel M) := by
  induction fuel generalizing M with
  | zero => constructor
  | succ j ih =>
    simp only [fibrePrune,Nat.succ_mul j,Nat.add_comm (j*_)]
    apply Within.bind
    · exact Within.spend (fibreDelete_bits c M bound) (Nat.add_le_add (by gcongr) (by gcongr))
    · intro N; split
      next sub => exact ih N ((Finset.card_le_card sub.subset).trans count)
      next => constructor

/-- A uniform upper bound for the number of bit operations per fibre, used
only in proofs. -/
def pinBound (W : Nat) := 10240*W^6

theorem fibrePool_allowance (C : PolyPreprocess.Catalog d) (qs : Input n d) (h : ArityBound k qs)
    {D : State n d} {P : Parameters C.apply D} (c : Coordinates P)
    (dim : P.totalDim ≤ extent C k n qs.length) (bound : ∀ x, (c.pin x).2 ≤ pinBound (extent C k n qs.length)) :
    let I := pool C.apply D qs
    Within (allowance C k n qs.length) (fibrePrune c (extent C k n qs.length) (I.card+1) I) := by
  intro I
  let W := extent C k n qs.length
  have pos : 1 ≤ W := extent_pos ..
  have cap : I.card ≤ W := (pool_bound C.apply D qs h).trans ((frame_bounds n qs.length d k).2.2.1.trans (frame_le_extent ..))
  have slots : I.card+1 ≤ 2*W := by omega
  have ds : 1+P.totalDim ≤ 2*W := by change _ ≤ W at dim; omega
  have tariff : Kernel.deletion.schedule.bits W ≤ 8192*W^20 :=
    (Kernel.deletion.schedule.polynomial pos).trans (Nat.mul_le_mul Kernel.deletion_bounds.2
      (Nat.pow_le_pow_right pos Kernel.deletion_bounds.1))
  apply (fibrePrune_bits c W _ I cap bound).mono
  calc
    _ ≤ (2*W)*((2*W)*(8192*W^20)+W*(2*W)*pinBound W) :=
      Nat.mul_le_mul slots (Nat.add_le_add (Nat.mul_le_mul (by omega) tariff) (by gcongr))
    _ = 32768*W^22+40960*W^9 := by unfold pinBound; ring
    _ ≤ Kernel.weight*W^24 := by
      have ge := pull_extent C k n qs.length
      change 32 ≤ W at ge
      have a := Nat.pow_le_pow_right pos (by decide : 9 ≤ 22)
      have b : 2*W^22 ≤ W^24 := by
        rw [show (24:Nat)=2+22 by decide,pow_add]; gcongr; nlinarith
      dsimp only [Kernel.weight]; omega
    _ ≤ _ := by dsimp only [W,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega

end ZhukCSP.PolyFieldTape
