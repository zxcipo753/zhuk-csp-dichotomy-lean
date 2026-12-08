import ZhukCSP.PolyDeletionCost
import ZhukCSP.PolyFamilyBitCost

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolySolve PolyMixed PolyWeakening
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def paidRound (L : Layout P) (qs : Input n d) (k width : Nat) : NetworkProgram n d (LinearStep P) := do
  if ← billed (Kernel.probes.schedule.bits width) (fun _ => request (qs,P.pin 0)) then return .answer true
  if P.totalDim = 0 then return .answer false
  let I := pool w D qs
  let M ← charge (Kernel.crucial.schedule.bits width) (fun _ => paidPrune P width (I.card+1) I)
  let W := network (M ∩ I)
  match ← billed (Kernel.probes.schedule.bits width) (fun _ => missingPoint P W) with
  | none => return .answer true
  | some t => paidSeparated L W k width t

theorem round_erase (L : Layout P) (qs : Input n d) (k width) :
    (paidRound L qs k width).erase = (round L qs).erase := by
  simp only [paidRound,round,erase_bind,erase_billed]
  congr 1; funext b; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · rfl
    simp only [erase_bind,erase_billed,erase_charge,prune_erase]
    congr 1; funext M
    congr 1; funext t; cases t <;> first | rfl | apply separated_erase
  · rfl

theorem round_within (C : PolyPreprocess.Catalog d) {D : State n d} {P : Parameters C.apply D}
    (L : Layout P) (qs : Input n d) (h : ArityBound k qs) :
    Within (10*allowance C k n qs.length) (paidRound L qs k (extent C k n qs.length)) := by
  let b := allowance C k n qs.length
  have bill := instruction_le C k n qs.length
  unfold paidRound
  apply (Within.bind (within_billed (fun _ => request (qs,P.pin 0)) (bill .probes) (query_local _)) (c := 9*b) _).mono (by dsimp [b]; omega)
  intro hit; cases hit
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · constructor
    let I := pool C.apply D qs
    let u := extent C k n qs.length
    have poolBudget : Within (2*b) (charge (Kernel.crucial.schedule.bits u) (fun _ => paidPrune P u (I.card+1) I)) :=
      Within.spend (poolAllowance C qs D h P) (by have z := bill .crucial; dsimp [b,u]; omega)
    apply (Within.bind poolBudget (c := 7*b) _).mono (by dsimp [b]; omega)
    intro M
    apply (Within.bind (within_billed (fun _ => missingPoint P (network (M ∩ pool C.apply D qs))) (bill .probes) (probes_local ..)) (c := 6*b) _).mono (by dsimp [b]; omega)
    intro opt; cases opt with
    | none => constructor
    | some t => exact separated_within C L _ _ t (pool_allowed C.apply D h Finset.inter_subset_right D)
  · constructor

/-- The ledger reads the actual shape of the current chart. These fields
include the original scalar widths even after several hyperplane cuts. -/
def stateWidth (s : ParameterState w D) :=
  max (max s.params.blocks s.params.totalDim) (max (Finset.univ.sup s.layout.width) (Finset.univ.sup s.params.p))

theorem width_le (s : ParameterState w D) (g : Geometry B s) : stateWidth s ≤ B :=
  max_le (max_le g.blocks g.dimension) (max_le (Finset.sup_le fun i _ => g.width i) (Finset.sup_le fun i _ => g.prime i))

theorem frame_le_extent (C : PolyPreprocess.Catalog d) (k n m) : frameSize n m d k ≤ extent C k n m := by
  apply Nat.mul_le_mul_right
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))

theorem cut_allowance (C : PolyPreprocess.Catalog d) {D : State n d} (s : ParameterState C.apply D)
    (r : Learned s.params.p s.params.dim) (g : Geometry (frameSize n rows d k) s) :
    (measuredCut s r).2 ≤ allowance C k n rows := by
  let W := extent C k n rows
  have coef : scale d k+1 ≤ tableScale C k := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have room := Nat.mul_le_mul_right (n+rows+1) coef
  rw [Nat.succ_mul] at room
  have size : frameSize n rows d k + 1 ≤ W := by dsimp only [frameSize,W,extent]; omega
  have pos := extent_pos C k n rows
  apply (measuredCut_cost s r g).trans
  calc
    _ ≤ Kernel.weight*W^24 := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left size 8).trans (Nat.pow_le_pow_right pos (by decide : 8 ≤ 24)))
    _ ≤ _ := by dsimp only [W,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega

def paidDrive (qs : Input n d) (k width : Nat) : Nat → ParameterState w D → NetworkProgram n d (DecisionStep n d)
  | 0,_ => pure (.answer false)
  | h+1,s => do
    let activeWidth := max width (stateWidth s)
    match ← paidRound s.layout qs k activeWidth with
    | .answer b => return .answer b
    | .reduce E => return .reduce E
    | .cut r _ =>
      let fitted := measuredCut s r
      charge (fitted.2+Kernel.slice.schedule.bits activeWidth) (fun _ => match fitted.1 with
        | none => pure (.answer false)
        | some z => paidDrive qs k width h z)

theorem drive_erase (qs : Input n d) (k width h) (s : ParameterState w D) :
    (paidDrive qs k width h s).erase = (drive qs h s).erase := by
  induction h generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [paidDrive,drive,erase_bind,round_erase]
    congr 1; funext u; cases u with
    | answer | reduce => rfl
    | cut r _ => dsimp only; rw [erase_charge,measuredCut_result]; cases s.cut r <;> first | rfl | apply ih

theorem drive_within (C : PolyPreprocess.Catalog d) (qs : Input n d) (arity : ArityBound k qs) (fuel)
    {D : State n d} (s : ParameterState C.apply D) (g : Geometry (frameSize n qs.length d k) s) :
    Within (fuel*(12*allowance C k n qs.length)) (paidDrive qs k (extent C k n qs.length) fuel s) := by
  let b := allowance C k n qs.length
  induction fuel generalizing s with
  | zero => constructor
  | succ j ih =>
    rw [paidDrive]
    rw [max_eq_left ((width_le s g).trans (frame_le_extent C k n qs.length))]
    apply (Within.bind (round_within C s.layout qs arity) (c := 2*b+j*(12*b)) _).mono (by dsimp only [b]; simp only [Nat.succ_mul]; omega)
    intro u; cases u with
    | answer | reduce => constructor
    | cut r _ =>
      apply Within.spend (b := j*(12*b))
      · simp only [measuredCut_result]
        cases hit : s.cut r with
        | none => constructor
        | some z => exact ih z (g.cut r hit)
      · have := instruction_le C k n qs.length .slice
        have cost := cut_allowance C s r g
        dsimp only [b]; omega

end ZhukCSP.PolyMeter
