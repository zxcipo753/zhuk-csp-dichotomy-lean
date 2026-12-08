import ZhukCSP.PolyCrucialSearch

namespace ZhukCSP.PolyWeakening

open Search PolyIrreducibility

variable {w : Op (Fin d) (m+2)} {D : State n d}

theorem initial_lifts (P : PolyLaws.Parameters w D) (qs : Input n d) (x) :
    P.Lifts (network (pool w D qs)) x ↔ P.Lifts qs x := by
  apply exists_congr; intro y
  apply and_congr_left; intro _
  have dom : InDomain y.values D := fun v => (y v).property
  exact (network_spec _ _).trans ((pool_spec dom).trans (and_iff_right dom))

theorem relax_lifts (P : PolyLaws.Parameters w D) (qs : Input n d) {M : Finset (Clause qs)}
    (sub : M ⊆ pool w D qs) {x} (h : P.Lifts qs x) : P.Lifts (network M) x := by
  obtain ⟨y,rows,lab⟩ := (initial_lifts P qs x).mpr h
  exact ⟨y,(network_spec _ _).mpr (fun c hc => (network_spec _ _).mp rows c (sub hc)),lab⟩

inductive Refinement (p dim : Fin k → Nat) where
  | full
  | empty
  | cut (row : PolyMixed.Learned p dim) (excluded : PolyMixed.Space p dim)

def finalPool (P : PolyLaws.Parameters w D) (qs : Input n d) (sub : Subsolver n d) :=
  (crucial (coversAll P sub) (pool w D qs)).1

/-- Test the initial affine basis, then weaken to a crucial network and
recover a separating equation there using only quotient-point queries. -/
def linkedRefine (P : PolyLaws.Parameters w D) (qs : Input n d) (sub : Subsolver n d) :
    Refinement P.p P.dim :=
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  if coversAll P sub (pool w D qs) then .full else
    let membership := P.test sub (network (finalPool P qs sub))
    match PolyMixed.firstMiss membership with
    | none => .full
    | some x => match PolyMixed.discover membership x with
      | none => .empty
      | some row => .cut row x

theorem linkedRefine_spec (law : LinearWeakeningLaw w) (P : PolyLaws.Parameters w D)
    (idem : Idempotent (sumOp (K := PolyMixed.Space P.p P.dim) (m+2))) (qs : Input n d)
    (cl : PolySolve.ClosedInput w qs) (sub : Subsolver n d)
    (ok : ∀ M ⊆ pool w D qs, ∀ t, sub (network M) (P.pin t) = true ↔ Sat (network M) (P.pin t))
    (ready : coversAll P sub (pool w D qs) = false → PolyLaws.Regular P (network (finalPool P qs sub))) :
    let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
    match linkedRefine P qs sub with
    | .full => ∀ x, P.Lifts qs x
    | .empty => ∀ x, ¬ P.Lifts qs x
    | .cut row t => (∀ x, P.Lifts qs x → PolyMixed.Accepts row x) ∧ ¬ PolyMixed.Accepts row t := by
  let _ : ∀ i, Fact (P.p i).Prime := fun i => ⟨P.prime i⟩
  dsimp only
  by_cases full : coversAll P sub (pool w D qs) = true
  · simp only [linkedRefine,full,ite_true]
    exact fun x => (initial_lifts P qs x).mp
      (((coversAll_iff P idem cl (Finset.Subset.refl _) sub (ok _ (Finset.Subset.refl _))).mp full) x)
  · simp only [linkedRefine,full,Bool.false_eq_true,ite_false]
    have miss : coversAll P sub (pool w D qs) = false := Bool.eq_false_iff.mpr full
    let M := finalPool P qs sub
    have terminal := crucial_spec (coversAll P sub) _ miss
    have le : M ⊆ pool w D qs := terminal.1
    let W := network M
    let test := P.test sub W
    have pre : PolyLaws.Premises P W := ⟨ready miss,search_coverage P idem qs cl sub ok miss⟩
    have absent : (PolyMixed.firstMiss test).isNone = false := terminal.2.1
    cases eqn : PolyMixed.firstMiss test with
    | none => simp [eqn] at absent
    | some t =>
      have rejected : test t = false := by
        have hit := List.find?_some (p := fun x => !test x) (l := PolyMixed.probes P.p P.dim) eqn
        simpa using hit
      have result := P.learned_cut law W pre sub (ok M le) t rejected
      dsimp only at result ⊢
      change (match (match PolyMixed.discover test t with
        | none => Refinement.empty
        | some row => Refinement.cut row t) with
        | .full => _
        | .empty => _
        | .cut _ _ => _)
      cases found : PolyMixed.discover test t with
      | none =>
        rw [show PolyMixed.discover (P.test sub W) t = none from found] at result
        exact fun x hx => result x (relax_lifts P qs le hx)
      | some row =>
        rw [show PolyMixed.discover (P.test sub W) t = some row from found] at result
        refine ⟨fun x hx => (result x).mpr (relax_lifts P qs le hx),fun ht => ?_⟩
        have good := (P.test_spec W sub (ok M le) t).mpr ((result t).mp ht)
        exact Bool.noConfusion (rejected.symm.trans good)

end ZhukCSP.PolyWeakening
