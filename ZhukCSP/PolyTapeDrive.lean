import ZhukCSP.PolyTapeCut
import ZhukCSP.PolyFibreRound

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolySolve PolyMixed PolyWeakening PolyFieldTape
variable {w : Op (Fin d) (m+2)} {D : State n d}

def tapeDrive (qs : Input n d) (k width : Nat) : (fuel : Nat) → (s : ParameterState w D) →
    Coordinates s.params → NetworkProgram n d (DecisionStep n d)
  | 0,_,_ => pure (.answer false)
  | fuel+1,s,c => do
    match ← fibreRound s.layout c qs k width with
    | .answer b => return .answer b
    | .reduce E => return .reduce E
    | .cut r _ =>
      let fit := tapeCut s c r
      charge (fit.2+1) fun _ => match fit.1.val with
        | none => pure (.answer false)
        | some z => tapeDrive qs k width fuel z.state z.tape

theorem tapeDrive_erase (qs : Input n d) (k width fuel) (s : ParameterState w D) (c : Coordinates s.params) :
    (tapeDrive qs k width fuel s c).erase = (drive qs fuel s).erase := by
  induction fuel generalizing s with
  | zero => rfl
  | succ j ih =>
    simp only [tapeDrive,drive,erase_bind,fibreRound_erase]
    congr 1; funext out; cases out with
    | answer | reduce => rfl
    | cut r _ =>
      dsimp only; rw [erase_charge]
      have spec := (tapeCut s c r).1.property
      cases h : (tapeCut s c r).1.val with
      | none => rw [h] at spec; rw [← spec]; rfl
      | some z => rw [z.chosen]; exact ih _ _

theorem tape_room (C : PolyPreprocess.Catalog d) (k n rows) :
    frameSize n rows d k + 1 ≤ extent C k n rows := by
  have coef : scale d k+1 ≤ tableScale C k := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have room := Nat.mul_le_mul_right (n+rows+1) coef
  rw [Nat.succ_mul] at room
  dsimp only [frameSize,extent]; omega

private theorem weight_allowance (C : PolyPreprocess.Catalog d) (k n rows) :
    Kernel.weight*(extent C k n rows)^24 ≤ allowance C k n rows := by
  dsimp only [extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega

theorem tapeDrive_within (C : PolyPreprocess.Catalog d) (qs : Input n d) (arity : ArityBound k qs) (fuel)
    {D : State n d} (s : ParameterState C.apply D) (c : Coordinates s.params)
    (g : Geometry (frameSize n qs.length d k) s) (cap : c.Bounded (extent C k n qs.length) fuel) :
    Within (fuel*(12*allowance C k n qs.length)) (tapeDrive qs k (extent C k n qs.length) fuel s c) := by
  let b := allowance C k n qs.length
  let W := extent C k n qs.length
  let B := frameSize n qs.length d k
  have room : B+1 ≤ W := tape_room ..
  have f := frame_bounds n qs.length d k
  have pos : 2 ≤ W := by have : 1 ≤ B := f.2.2.2; omega
  have pay : Kernel.weight*W^24 ≤ b := weight_allowance ..
  induction fuel generalizing s with
  | zero => constructor
  | succ j ih =>
    have dim (i) : s.params.dim i ≤ W :=
      (Finset.single_le_sum (f := s.params.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (g.dimension.trans (Nat.le_of_lt room))
    have boundedPins (x) : (c.pin x).2 ≤ pinBound W := by
      have pin := c.pin_bits x cap dim (fun i => (g.prime i).trans (Nat.le_of_lt room))
        ((domain_slots D).trans (f.1.trans (Nat.le_of_lt room))) ((Nat.le_succ d).trans (f.2.1.trans (Nat.le_of_lt room)))
      have rise := Nat.pow_le_pow_left (by omega : W+1 ≤ 2*W) 6
      rw [mul_pow] at rise
      change _ ≤ 160*(W+1)^6 at pin; unfold pinBound; omega
    rw [tapeDrive]
    have roundCost := fibreRound_within C s.layout c qs arity (g.dimension.trans (Nat.le_of_lt room))
      (fun i => (g.prime i).trans (Nat.le_of_lt room)) (g.blocks.trans (Nat.le_of_lt room)) cap
      (fun i => (g.width i).trans (Nat.le_of_lt room)) boundedPins
    apply (Within.bind roundCost (c := b+j*(12*b)) _).mono
      (by dsimp only [b]; simp only [Nat.succ_mul]; omega)
    intro step; cases step with
    | answer | reduce => constructor
    | cut r _ =>
      apply Within.spend (b := j*(12*b))
      · cases (tapeCut s c r).1.val with
        | none => constructor
        | some z => exact ih z.state z.tape (g.cut r z.chosen) (z.bounded cap dim)
      · have work := tapeCut_bits s c r g
        have rise := Nat.pow_le_pow_left room 3
        have level := Nat.pow_le_pow_right (by omega : 1 ≤ W) (by decide : 3 ≤ 24)
        dsimp only [Kernel.weight] at pay
        change _ ≤ 100*(B+1)^3 at work
        have positive := Nat.one_le_pow 24 W (by omega)
        omega

end ZhukCSP.PolyMeter
