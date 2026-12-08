import ZhukCSP.PolyComponentRefinement
import ZhukCSP.PolyRegularDomains

namespace ZhukCSP.PolySolve

open Search PolyLaws PolyLaws.Parameters PolyCoordinate PolyCheckTuple PolyWeakening PolyIrreducibility PolyMixed
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}

inductive LinearStep (P : Parameters w D) where
  | answer (b : Bool)
  | reduce (E : State n d)
  | cut (r : Learned P.p P.dim) (t : Space P.p P.dim)

def LinearStep.ofRefinement (P : Parameters w D) : Refinement P.p P.dim → LinearStep P
  | .empty => .answer false
  | .full => .answer true
  | .cut r t => .cut r t

def LinearStep.Valid (qs : Input n d) (P : Parameters w D) :
    LinearStep P → Prop :=
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  fun step => match step with
    | .answer b => b = true ↔ ∃ x, P.Lifts qs x
    | .reduce E => E ⊂ D ∧ DomainsClosed (fun _ => w) E ∧ ∀ s, NetworkSolution (listNetwork qs) D s → InDomain s E
    | .cut r t => (∀ x, P.Lifts qs x → Accepts r x) ∧ ¬ Accepts r t

/-- Try the origin, weaken to a crucial instance, and compute one equation.
A failed regularity check returns the domain values supported by that check. -/
def linearRound (L : Layout P) (sub : Subsolver n d) (qs : Input n d) : LinearStep P :=
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  if P.test sub qs 0 then .answer true else if P.totalDim = 0 then .answer false else
  let W := network (finalPool P qs sub)
  match firstMiss (P.test sub W) with
  | none => .answer true
  | some t =>
    let E := regularDomains sub w W D
    if E ≠ D then .reduce E else
    match (List.finRange n).find? (PolyNonlinked.canSplit W D) with
    | some u => .ofRefinement P (L.refineAt sub W u t)
    | none => match discover (P.test sub W) t with
      | none => .answer false
      | some row => .cut row t

structure RoundQueries (L : Layout P) (sub : Subsolver n d) (qs : Input n d) : Prop where
  origin : sub qs (P.pin 0) = true ↔ Sat qs (P.pin 0)
  quotient : ∀ M ⊆ pool w D qs, ∀ t, sub (network M) (P.pin t) = true ↔ Sat (network M) (P.pin t)
  checks : Checks sub w (network (finalPool P qs sub)) D
  component : let W := network (finalPool P qs sub)
    CycleConsistent (listNetwork W) D → ∀ u, PolyNonlinked.canSplit W D u = true →
      ∀ mask, UsesMask L.scalar mask → ∀ a, (u,a) ∈ D → let E := part W D mask (u,a)
        sub W E = true ↔ Sat W E

theorem linearRound_valid (L : Layout P) (hp : scalarOK P) (sub : Subsolver n d) (qs : Input n d)
    (law : LinearWeakeningLaw w) (hw : SpecialWNU w) (cl : ClosedInput w qs)
    (live : ∀ v, ∃ a, (v,a) ∈ D)
    (free : ∀ v, BinaryFree (singleAlg (domainOp P.closed v)) ∧ CenterFree (domainOp P.closed v))
    (q : RoundQueries L sub qs) : (linearRound L sub qs).Valid qs P := by
  let _ (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩
  let M := finalPool P qs sub
  let W := network M
  have origin : P.test sub qs 0 = true ↔ P.Lifts qs 0 := q.origin.trans (P.pin_iff qs 0)
  unfold linearRound; dsimp only
  split
  next hit => exact ⟨fun _ => ⟨0,origin.mp hit⟩,fun _ => rfl⟩
  next no =>
    split
    next zero => exact ⟨by simp,fun ⟨x,h⟩ => (no (origin.mpr ((zero_param P zero x) ▸ h))).elim⟩
    next =>
      have idem := space_idem P hp
      have notAll : coversAll P sub (pool w D qs) = false := by
        apply Bool.eq_false_iff.mpr; intro full
        exact no (origin.mpr ((initial_lifts P qs 0).mp (((coversAll_iff P idem cl (Finset.Subset.refl _) sub
          (q.quotient _ (Finset.Subset.refl _))).mp full) 0)))
      obtain ⟨le,reject,_⟩ := crucial_spec (coversAll P sub) _ notAll
      have bound : M ⊆ pool w D qs := le
      have closedW := frontier_closed cl P.closed bound
      have spec := P.test_spec W sub (q.quotient M bound)
      cases miss : firstMiss (P.test sub W) with
      | none =>
        change (firstMiss (P.test sub W)).isNone = false at reject
        simp [miss] at reject
      | some t =>
        have bad : P.test sub W t = false := by simpa using List.find?_some (p := fun x => !P.test sub W x) miss
        have absent : ¬ P.Lifts W t := fun h => Bool.noConfusion (bad.symm.trans ((spec t).mpr h))
        have cov := search_coverage P idem qs cl sub q.quotient notAll
        have facts := regularDomains_spec sub W closedW P.closed live q.checks
        dsimp only
        split
        next ne =>
          refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨facts.1,ne⟩,facts.2.1,fun s h => facts.2.2.1 s ⟨h.1,?_⟩⟩
          exact (network_spec ..).mpr (fun c hc => (pool_spec h.1).mpr h c (bound hc))
        next same =>
          obtain ⟨cc,irr,simult⟩ := facts.2.2.2 (Classical.not_not.mp same)
          cases root : (List.finRange n).find? (PolyNonlinked.canSplit W D) with
          | some u =>
            have split := List.find?_some root
            have result := L.refineAt_spec hp sub W u split closedW hw.1.2.1 (q.component cc u split) t absent
            change (LinearStep.ofRefinement P (L.refineAt sub W u t)).Valid qs P
            cases step : L.refineAt sub W u t with
            | full => rw [step] at result; exact result.elim
            | empty =>
              rw [step] at result
              exact ⟨by simp,fun ⟨x,h⟩ => (result x (relax_lifts P qs bound h)).elim⟩
            | cut r t =>
              rw [step] at result
              exact ⟨fun x h => result.1 x (relax_lifts P qs bound h),result.2⟩
          | none =>
            have nf := crucial_not_fragmented P W t absent (fun r => cov r t)
            have pre : Premises P W := ⟨⟨hw,live,closedW,cc,irr,split_or_linked W D nf cc.1 root,free,simult⟩,cov⟩
            have result := P.learned_cut law W pre sub (q.quotient M bound) t bad
            dsimp only at result ⊢
            cases e : discover (P.test sub W) t with
            | none =>
              rw [e] at result
              exact ⟨by simp,fun ⟨x,h⟩ => (result x (relax_lifts P qs bound h)).elim⟩
            | some r =>
              rw [e] at result
              exact ⟨fun x h => (result x).mpr (relax_lifts P qs bound h),fun h => absent ((result t).mp h)⟩

end ZhukCSP.PolySolve
