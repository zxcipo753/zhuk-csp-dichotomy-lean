import ZhukCSP.PolyLinkedChecks

namespace ZhukCSP.PolySolve

open Search PolyIrreducibility PolyWeakening PolyLaws

variable {w : Op (Fin d) (m+2)} {D : State n d}

def scalarOK (P : Parameters w D) := ∀ i, ∀ a : ZMod (P.p i), (∑ _ : Fin (m+2), a) = a

instance scalarDec (P : Parameters w D) : Decidable (scalarOK P) := by
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  unfold scalarOK; infer_instance

theorem space_idem (P : Parameters w D) (h : scalarOK P) :
    Idempotent (sumOp (K := PolyMixed.Space P.p P.dim) (m+2)) := by
  intro x; funext i j
  simpa only [sumOp,Finset.sum_apply] using h i (x i j)

def linearLoop (sub : Subsolver n d) (qs : Input n d) : Nat → Parameters w D → Option Bool
  | 0, _ => none
  | fuel+1, P =>
    if P.test sub qs 0 then some true else
    if P.totalDim = 0 then some false else
    if hp : scalarOK P then
      let F := finalPool P qs sub
      if regularTest sub w (network F) D then
        match linkedRefine P qs sub with
        | .full => some true
        | .empty => some false
        | .cut row _ => match P.slice hp row with
          | none => some false
          | some Q => linearLoop sub qs fuel Q
      else none
    else none

theorem zero_param (P : Parameters w D) (h : P.totalDim = 0) (x : PolyMixed.Space P.p P.dim) : x = 0 := by
  funext i j
  have le := Finset.single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change P.dim i ≤ P.totalDim at le
  have hj := j.isLt; omega

/-- Correctness of the linked loop relative to its table-decision subroutine.
The latter is called on quotient pins, projected pins, and unary pins after
simultaneous weakening. The outer domain solver must supply those calls. -/
theorem linearLoop_correct (sub : Subsolver n d) (correct : ∀ Q E, sub Q E = true ↔ Sat Q E)
    (law : LinearWeakeningLaw w) (hw : SpecialWNU w) (qs : Input n d) (cl : ClosedInput w qs)
    (free : ∀ (P : Parameters w D) v, BinaryFree (singleAlg (domainOp P.closed v)) ∧ CenterFree (domainOp P.closed v))
    (fuel) (P : Parameters w D) (b) (answer : linearLoop sub qs fuel P = some b) :
    b = true ↔ ∃ x, P.Lifts qs x := by
  induction fuel generalizing P with
  | zero => contradiction
  | succ k ih =>
    rw [linearLoop] at answer
    split at answer
    next yes => cases answer; exact ⟨fun _ => ⟨_,(P.test_spec qs sub (fun _ => correct ..) 0).mp yes⟩,fun _ => rfl⟩
    next no =>
      split at answer
      next zero =>
        cases answer; refine ⟨by simp,?_⟩
        rintro ⟨x,hx⟩; exfalso; exact no ((P.test_spec qs sub (fun _ => correct ..) 0).mpr ((zero_param P zero x) ▸ hx))
      next =>
        split at answer
        next hp =>
          dsimp only at answer
          split at answer
          next checked =>
            have bounds := FiniteDescent.subset _ (drop_sub (coversAll P sub)) (pool w D qs)
            have ready := regularTest_spec P hw (free P) _ (frontier_closed cl P.closed bounds)
              sub (fun _ _ => (correct ..).mp) (fun _ _ => correct ..) checked
            have rule := linkedRefine_spec law P (space_idem P hp) qs cl sub (fun _ _ _ => correct ..) (fun _ => ready)
            dsimp only at rule
            cases step : linkedRefine P qs sub with
            | full =>
              rw [step] at answer rule; cases answer
              exact ⟨fun _ => ⟨0,rule 0⟩,fun _ => rfl⟩
            | empty =>
              rw [step] at answer rule; cases answer
              exact ⟨by simp,fun ⟨x,h⟩ => (rule x h).elim⟩
            | cut row t =>
              rw [step] at answer rule; dsimp only at answer rule
              have cut := P.slice_spec hp qs row
              dsimp only at cut
              cases e : P.slice hp row with
              | none =>
                rw [e] at answer cut; cases answer
                exact ⟨by simp,fun ⟨x,h⟩ => (cut x (rule.1 x h)).elim⟩
              | some Q =>
                rw [e] at answer cut
                exact (ih Q answer).trans (cut.1.trans
                  ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,rule.1 x h⟩⟩)
          next => contradiction
        next => contradiction

def tryLinear (P : Parameters w D) (sub : Subsolver n d) (qs : Input n d) :=
  linearLoop sub qs (P.totalDim+1) P

end ZhukCSP.PolySolve
