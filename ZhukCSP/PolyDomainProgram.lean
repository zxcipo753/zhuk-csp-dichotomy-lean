import ZhukCSP.PolyDriverProgram

namespace ZhukCSP.PolyMeter

open Search PolyWeakening Program PolyLaws PolyLaws.Parameters PolySolve PolyPreprocess PolyIrreducibility PolyProjection
variable {S : Signature} {T : Template S (Fin d)}

def initialState (C : PolyPreprocess.Catalog d) (cert : C.Valid T) {D : State n d}
    (dom : DomainsClosed (fun _ => C.apply) D) (live : ∀ v, ∃ a, (v,a) ∈ D) : ParameterState C.apply D :=
  let cols := columnsAt C.charts D
  let ok := lookup_exact C.charts cert.coordinates dom live
  ⟨initial dom cols ok,initialLayout dom cols ok,initial_scalar_ok dom cols ok cert.special.1.2.1⟩

def domain (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (qs : Input n d) (D : State n d) :
    NetworkProgram n d (DecisionStep n d) := do
  let E := (cyclePrune (listNetwork qs) D).1
  if E ≠ D then return .reduce E
  if live : locallyInhabited qs D = true then
    if largest D ≤ 1 then return .answer true
    match Algorithm.tryCharts qs D (fieldCharts []) with
    | some b => return .answer b
    | none => match (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some u => return .answer (← component qs D (fun _ _ => true) u)
      | none =>
        let F ← projected qs D
        if F ≠ D then return .reduce F
        match pick D (lookup C.cuts) with
        | some c => return .reduce (side D c.move true)
        | none =>
          if dom : ∀ v (x : Tuple (Fin d) (C.excessArity+2)), (∀ j, (v,x j) ∈ D) → (v,C.apply x) ∈ D then
            let s := initialState C cert dom (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1)
            drive qs (s.params.totalDim+1) s
          else return .answer false
  else return .answer false

theorem domain_value (o : Query n d → Bool) (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (qs : Input n d) (D : State n d) :
    value o (domain C cert qs D) = domainRound C cert (Function.curry o) [] qs D := by
  unfold domain domainRound; dsimp only; split
  · rfl
  split
  next live =>
    split
    · rfl
    cases Algorithm.tryCharts qs D (fieldCharts []) with
    | some => rfl
    | none =>
      cases (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some => simp only [value_bind,component_value,value_pure]
      | none =>
        simp only [value_bind,projected_value]; split
        · rfl
        cases pick D (lookup C.cuts) with
        | some => rfl
        | none => dsimp only; split <;> first | rfl | apply drive_value
  next => rfl

def domainCalls (B : Nat) := B+(B+1)*roundCalls B

theorem domain_fits (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (qs : Input n d) (D : State n d)
    (arity : ArityBound k qs) : Fits (allowed n d k qs.length) 0
      (domainCalls (frameSize n qs.length d k)) (domain C cert qs D) := by
  let B := frameSize n qs.length d k
  have f := frame_bounds n qs.length d k
  have size := (domain_slots D).trans f.1
  unfold domain domainCalls; dsimp only; split
  · constructor
  split
  next live =>
    split
    · constructor
    cases Algorithm.tryCharts qs D (fieldCharts []) with
    | some => constructor
    | none =>
      cases (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some u =>
        dsimp only
        have fit := component_fits qs D (fun _ _ => true) u (fun _ _ => parent_allowed qs arity _)
        apply (fit.mono (by rfl) ((Nat.le_succ _).trans (f.2.1.trans (Nat.le_add_right B ((B+1)*roundCalls B))))).bind (b' := 0) (q' := 0)
        intro _; constructor
      | none =>
        have pins := domainFilter_fits D (fun z => request (query qs D z.1,queryDom (pairs qs D) D z.1 z.2))
          (fun z _ => request_fits _ ⟨query_arity arity D _,by simpa only [query,List.length_map] using (parent_allowed qs arity D).2⟩ :
            ∀ z ∈ D, Fits (allowed n d k qs.length) 0 1 _)
        apply (pins.mono (by rfl) (by simpa using size : D.card*1 ≤ B)).bind (b' := 0)
        intro F; split
        · constructor
        cases pick D (lookup C.cuts) with
        | some => constructor
        | none =>
          dsimp only; split
          next dom =>
            let s := initialState C cert dom (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1)
            have geo := initial_geometry C cert dom (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1) k qs.length
            exact (drive_fits qs arity _ s geo).mono (by rfl) (Nat.mul_le_mul_right _ (Nat.add_le_add_right geo.dimension 1))
          next => constructor
  next => constructor

end ZhukCSP.PolyMeter
