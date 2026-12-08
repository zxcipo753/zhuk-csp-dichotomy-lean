import ZhukCSP.PolyInitialBounds

namespace ZhukCSP.PolySolve

open Search PolyLaws PolyIrreducibility PolyWeakening

variable {w : Op (Fin d) (m+2)} {D : State n d}

/-- A rejected check in the actual chain of successful parameter cuts.
Every edge records the computed row and the computed new parameters. -/
inductive FailedCheck (sub : Subsolver n d) (qs : Input n d) : Parameters w D → Prop where
  | scalar (P) : ¬ scalarOK P → FailedCheck sub qs P
  | network (P) : regularTest sub w (network (finalPool P qs sub)) D = false → FailedCheck sub qs P
  | cut {P Q} (hp : scalarOK P) {r t} : linkedRefine P qs sub = .cut r t →
      P.slice hp r = some Q → FailedCheck sub qs Q → FailedCheck sub qs P

/-- With one more unit of fuel than the initial scalar dimension, an
unresolved output traces to an algebra or network check. A successful
equation cannot consume the last unit of fuel. -/
theorem no_fuel_failure (sub : Subsolver n d) (correct : ∀ Q E, sub Q E = true ↔ Sat Q E)
    (law : LinearWeakeningLaw w) (hw : SpecialWNU w) (qs : Input n d) (cl : ClosedInput w qs)
    (free : ∀ (P : Parameters w D) v, BinaryFree (singleAlg (domainOp P.closed v)) ∧ CenterFree (domainOp P.closed v))
    (fuel) (P : Parameters w D) (room : P.totalDim < fuel)
    (unresolved : linearLoop sub qs fuel P = none) : FailedCheck sub qs P := by
  induction fuel generalizing P with
  | zero => omega
  | succ k ih =>
    rw [linearLoop] at unresolved
    split at unresolved
    next => contradiction
    next =>
      split at unresolved
      next => contradiction
      next =>
        split at unresolved
        next hp =>
          dsimp only at unresolved
          split at unresolved
          next checked =>
            have bounds := FiniteDescent.subset _ (drop_sub (coversAll P sub)) (pool w D qs)
            have ready := regularTest_spec P hw (free P) _ (frontier_closed cl P.closed bounds)
              sub (fun _ _ => (correct ..).mp) (fun _ _ => correct ..) checked
            have rule := linkedRefine_spec law P (space_idem P hp) qs cl sub (fun _ _ _ => correct ..) (fun _ => ready)
            dsimp only at rule
            cases e : linkedRefine P qs sub with
            | full => rw [e] at unresolved; contradiction
            | empty => rw [e] at unresolved; contradiction
            | cut r t =>
              rw [e] at unresolved rule
              dsimp only at unresolved rule
              cases nextP : P.slice hp r with
              | none => rw [nextP] at unresolved; contradiction
              | some Q =>
                have spec := P.slice_spec hp qs r
                dsimp only at spec
                rw [nextP] at spec unresolved
                have drop := spec.2 ⟨t,rule.2⟩
                exact .cut hp e nextP (ih Q (by omega) unresolved)
          next bad => exact .network P (Bool.eq_false_iff.mpr bad)
        next bad => exact .scalar P bad

end ZhukCSP.PolySolve
