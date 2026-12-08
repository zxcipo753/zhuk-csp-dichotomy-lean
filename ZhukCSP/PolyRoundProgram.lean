import ZhukCSP.PolyQuerySizes

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolyIrreducibility PolyWeakening PolySolve PolyMixed
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def regular (w : Op (Fin d) (m+2)) (W : Input n d) (D : State n d) : NetworkProgram n d (State n d) := do
  let E := (cyclePrune (listNetwork W) D).1
  if E ≠ D then return E
  let F ← projected W D
  if F ≠ D then return F
  simultaneous w W D

theorem regular_value (o : Query n d → Bool) (W : Input n d) :
    value o (regular w W D) = regularDomains (Function.curry o) w W D := by
  unfold regular regularDomains; dsimp only
  split
  · rfl
  · simp only [value_bind,projected_value]
    split <;> first | rfl | exact simultaneous_value ..

def separated (L : Layout P) (W : Input n d) (t : Space P.p P.dim) : NetworkProgram n d (LinearStep P) := do
  let E ← regular w W D
  if E ≠ D then return .reduce E
  match (List.finRange n).find? (PolyNonlinked.canSplit W D) with
  | some u => return .ofRefinement P (← componentCut L W u t)
  | none => match ← recover (fun x => request (W,P.pin x)) t with
    | none => return .answer false
    | some row => return .cut row t

def round (L : Layout P) (qs : Input n d) : NetworkProgram n d (LinearStep P) := do
  if ← request (qs,P.pin 0) then return .answer true
  if P.totalDim = 0 then return .answer false
  let allRows := pool w D qs
  let M ← prunePool P (allRows.card+1) allRows
  let W := network (M ∩ allRows)
  match ← missingPoint P W with
  | none => return .answer true
  | some t => separated L W t

theorem round_value (o : Query n d → Bool) (L : Layout P) (qs : Input n d) :
    value o (round L qs) = linearRound L (Function.curry o) qs := by
  let sub := Function.curry o
  let init := pool w D qs
  let M := finalPool P qs sub
  let W := network M
  have subset : M ⊆ init := FiniteDescent.subset _ (drop_sub (coversAll P sub)) _
  have actual : value o (prunePool P (init.card+1) init) = M := prunePool_value o P _ init (Nat.lt_succ_self _)
  simp only [round,linearRound,value_bind,value_request]
  change value o (if sub qs (P.pin 0) then _ else _) = (if sub qs (P.pin 0) then _ else _)
  split <;> rename_i first
  · rfl
  split <;> rename_i dim
  · rfl
  simp only [value_bind,show value o (prunePool P ((pool w D qs).card+1) (pool w D qs)) = M from actual,
    show M ∩ pool w D qs = M from Finset.inter_eq_left.mpr subset,missingPoint_value]
  change value o (match firstMiss (P.test sub W) with | none => pure _ | some t => separated L W t) =
    (match firstMiss (P.test sub W) with | none => _ | some t => _)
  cases found : firstMiss (P.test sub W) with
  | none => rfl
  | some t =>
    simp only [separated,value_bind,regular_value]
    split <;> rename_i e
    · rfl
    change value o (match (List.finRange n).find? (PolyNonlinked.canSplit W D) with | some u => _ | none => _) =
      (match (List.finRange n).find? (PolyNonlinked.canSplit W D) with | some u => _ | none => _)
    cases (List.finRange n).find? (PolyNonlinked.canSplit W D) with
    | some => simp only [value_bind,componentCut_value,value_pure]; rfl
    | none =>
      simp only [value_bind,recover_value,value_request]
      change value o (match discover (P.test sub W) t with | none => pure _ | some row => pure (LinearStep.cut row t)) =
        (match discover (P.test sub W) t with | none => _ | some row => _)
      cases discover (P.test sub W) t <;> rfl

end ZhukCSP.PolyMeter
