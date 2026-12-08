import ZhukCSP.PolyLinearRound
import ZhukCSP.PolyChartDimension

namespace ZhukCSP.PolySolve

open Search PolyLaws PolyLaws.Parameters PolyMixed PolyIrreducibility PolyGaussian

variable {w : Op (Fin d) (m+2)} {D : State n d}

structure ParameterState (w : Op (Fin d) (m+2)) (D : State n d) where
  params : Parameters w D
  layout : Layout params
  scalar : scalarOK params

def ParameterState.cut (s : ParameterState w D) (r : Learned s.params.p s.params.dim) :
    Option (ParameterState w D) :=
  let P := s.params
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  let ans := blockBuffer (fun i => parametrize (P.dim i) (cutRows r i))
  if good : ∀ i, (ans i).isSome then
    let F i := (ans i).get (good i)
    have found i : F i ∈ parametrize (P.dim i) (cutRows r i) := by
      simpa only [ans,blockBuffer_eq] using (show F i ∈ ans i from (Option.some_get (good i)).symm)
    let Q := P.substitute F (fun i => eval_sum (s.scalar i) (found i))
    some ⟨Q,⟨s.layout.width,s.layout.address,s.layout.modulus,s.layout.covers⟩,s.scalar⟩
  else none

theorem ParameterState.cut_params (s : ParameterState w D) (r : Learned s.params.p s.params.dim) :
    (s.cut r).map ParameterState.params = s.params.slice s.scalar r := by
  unfold ParameterState.cut Parameters.slice; dsimp only; split <;> rfl

inductive DecisionStep (n d : Nat) where
  | answer (b : Bool)
  | reduce (E : State n d)

def DecisionStep.Valid (qs : Input n d) (P : Parameters w D) : DecisionStep n d → Prop
  | .answer b => b = true ↔ ∃ x, P.Lifts qs x
  | .reduce E => E ⊂ D ∧ DomainsClosed (fun _ => w) E ∧ ∀ s, NetworkSolution (listNetwork qs) D s → InDomain s E

def linearDriver (sub : Subsolver n d) (qs : Input n d) : Nat → ParameterState w D → DecisionStep n d
  | 0, _ => .answer false
  | k+1, s => match linearRound s.layout sub qs with
    | .answer b => .answer b
    | .reduce E => .reduce E
    | .cut r _ => match s.cut r with
      | none => .answer false
      | some z => linearDriver sub qs k z

theorem linearDriver_valid (sub : Subsolver n d) (qs : Input n d) (law : LinearWeakeningLaw w)
    (hw : SpecialWNU w) (cl : ClosedInput w qs) (live : ∀ v, ∃ a, (v,a) ∈ D)
    (free : ∀ (P : Parameters w D) v, BinaryFree (singleAlg (domainOp P.closed v)) ∧ CenterFree (domainOp P.closed v))
    (queries : ∀ s : ParameterState w D, RoundQueries s.layout sub qs) (fuel) (s : ParameterState w D)
    (room : s.params.totalDim < fuel) : (linearDriver sub qs fuel s).Valid qs s.params := by
  induction fuel generalizing s with
  | zero => omega
  | succ k ih =>
    let _ (i : Fin s.params.blocks) : Fact (s.params.p i).Prime := ⟨s.params.prime i⟩
    have rule := linearRound_valid s.layout s.scalar sub qs law hw cl live (free s.params) (queries s)
    rw [linearDriver]
    cases action : linearRound s.layout sub qs with
    | answer b => exact (action ▸ rule : (LinearStep.answer b).Valid qs s.params)
    | reduce E => exact (action ▸ rule : (LinearStep.reduce E).Valid qs s.params)
    | cut r t =>
      have cut : (∀ x, s.params.Lifts qs x → Accepts r x) ∧ ¬ Accepts r t := (action ▸ rule : (LinearStep.cut r t).Valid qs s.params)
      have spec := s.params.slice_spec s.scalar qs r
      dsimp only at spec ⊢
      rw [← s.cut_params] at spec
      cases h : s.cut r with
      | none =>
        rw [h] at spec
        exact ⟨by simp,fun ⟨x,hx⟩ => (spec x (cut.1 x hx)).elim⟩
      | some z =>
        rw [h] at spec; dsimp only [Option.map_some] at spec
        have drop := spec.2 ⟨t,cut.2⟩
        have step := ih z (by omega)
        have equiv : (∃ y, z.params.Lifts qs y) ↔ ∃ x, s.params.Lifts qs x :=
          spec.1.trans ⟨fun ⟨x,hx,_⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ => ⟨x,hx,cut.1 x hx⟩⟩
        change (linearDriver sub qs k z).Valid qs _
        cases e : linearDriver sub qs k z with
        | answer b => exact (e ▸ step : (DecisionStep.answer b).Valid qs z.params).trans equiv
        | reduce E => exact (e ▸ step : (DecisionStep.reduce E).Valid qs z.params)

end ZhukCSP.PolySolve
