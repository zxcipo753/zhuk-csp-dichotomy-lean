import ZhukCSP.PolyRoundBudget

namespace ZhukCSP.PolyMeter

open Search PolyWeakening PolyIrreducibility Program PolyLaws PolyLaws.Parameters PolySolve PolyMixed

variable {w : Op (Fin d) (m+2)} {D : State n d}

def drive (qs : Input n d) : Nat → ParameterState w D → NetworkProgram n d (DecisionStep n d)
  | 0, _ => pure (.answer false)
  | j+1,s => do
    match ← round s.layout qs with
    | .answer b => return .answer b
    | .reduce E => return .reduce E
    | .cut r _ => match s.cut r with
      | none => return .answer false
      | some z => drive qs j z

theorem drive_value (o : Query n d → Bool) (qs : Input n d) (j) (s : ParameterState w D) :
    value o (drive qs j s) = linearDriver (Function.curry o) qs j s := by
  induction j generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [drive,linearDriver,value_bind,round_value]
    cases linearRound s.layout (Function.curry o) qs with
    | answer | reduce => rfl
    | cut r _ => dsimp only; cases s.cut r <;> first | rfl | apply ih

theorem drive_fits (qs : Input n d) (arity : ArityBound k qs) (j) (s : ParameterState w D)
    (g : Geometry (frameSize n qs.length d k) s) :
    Fits (allowed n d k qs.length) 0 (j*roundCalls (frameSize n qs.length d k)) (drive qs j s) := by
  induction j generalizing s with
  | zero => constructor
  | succ h ih =>
    simp only [drive,Nat.succ_mul,Nat.add_comm (h*_)]
    apply (round_fits s arity g).bind (b' := 0)
    intro a; cases a with
    | answer | reduce => constructor
    | cut r _ =>
      dsimp only
      cases hit : s.cut r with
      | none => constructor
      | some z => exact ih z (g.cut r hit)

end ZhukCSP.PolyMeter
