import ZhukCSP.PrimDomainTests

namespace ZhukCSP.Stored
open Search PolyPreprocess

inductive DomainResult (X : Type) where
  | answer (value : Bool)
  | reduce (domain : X)
  | linear

def DomainResult.view : DomainResult (Board n d Bool) → DomainResult (State n d)
  | .answer b => .answer b
  | .reduce D => .reduce (domainSet D)
  | .linear => .linear

private def choose (condition : Prim Bool) (yes no : Unit → Prim α) :=
  Prim.seq condition fun b => Prim.branch b yes no

private theorem choose_value (c : Prim Bool) (yes no : Unit → Prim α) :
    (choose c yes no).1 = (if c.1 then (yes ()).1 else (no ()).1) := by
  change (Prim.branch c.1 _ _).1 = _
  cases c.1 <;> rfl

private def dispatch (start : Prim (Option α)) (miss : Unit → Prim β) (hit : α → Prim β) := do
  let value ← start
  let _ ← Prim.tag
  match value with
  | none => miss ()
  | some x => hit x

private theorem dispatch_value (start : Prim (Option α)) (no : Unit → Prim β) (yes : α → Prim β) :
    (dispatch start no yes).1 = (match start.1 with | none => (no ()).1 | some x => (yes x).1) := by
  change (match start.1 with | none => no () | some x => yes x).1 = _
  cases start.1 <;> rfl

def cutOrLinear (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) :
    Prim (DomainResult (Board n d Bool)) :=
  dispatch (selectCut tree D) (fun _ => Prim.ret .linear)
    (fun c => Prim.seq (applyCut D c.1 c.2) (fun X => Prim.ret (.reduce X)))

def afterProjection (book : ProjectionBook k) (tree : LookupTree (Fin d) (FibreData d))
    (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool) :=
  Prim.seq (filterProjections book qs D b child) fun X =>
    choose (domainEq X D) (fun _ => cutOrLinear tree D) (fun _ => Prim.ret (.reduce X))

def splitOrProject (book : ProjectionBook k) (tree : LookupTree (Fin d) (FibreData d)) (colours : List (Fin d))
    (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool) :=
  dispatch (findRoot qs D) (fun _ => afterProjection book tree qs D b child) fun u => do
    let allow ← board n d (fun _ => Prim.ret true)
    let hit ← checkTuple colours qs D allow u (child qs)
    return .answer hit

/-- One domain round either decides, supplies a strict smaller domain, or enters
the parameter algorithm. The optional prime-field shortcut can be omitted. -/
def nonlinearRound (book : ProjectionBook k) (tree : LookupTree (Fin d) (FibreData d)) (colours : List (Fin d))
    (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool) :=
  Prim.seq (cycle qs D) fun fixed =>
    choose (domainEq fixed D) (fun _ =>
      choose (isLive qs D) (fun _ =>
        choose (isTiny D) (fun _ => Prim.ret (.answer true)) (fun _ =>
          splitOrProject book tree colours qs D b child)) (fun _ => Prim.ret (.answer false)))
      (fun _ => Prim.ret (.reduce fixed))

def referenceCut (C : PolyPreprocess.Catalog d) (D : State n d) : DomainResult (State n d) :=
  match pick D (lookup C.cuts) with
  | none => .linear
  | some c => .reduce (side D c.move true)

def referenceStep (C : PolyPreprocess.Catalog d) (sub : PolyIrreducibility.Subsolver n d) (qs : Input n d) (D : State n d) :
    DomainResult (State n d) :=
  let fixed := (cyclePrune (listNetwork qs) D).1
  if fixed = D then
    if locallyInhabited qs D then
      if PolySolve.largest D ≤ 1 then .answer true else
      match (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some u => .answer (PolyCheckTuple.check sub qs D (fun _ _ => true) u)
      | none =>
        let X := PolyIrreducibility.filterPins sub qs D
        if X = D then referenceCut C D else .reduce X
    else .answer false
  else .reduce fixed

theorem cycle_network (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    domainSet (cycle qs D).1 = (cyclePrune (listNetwork (network qs)) (domainSet D)).1 := by
  change domainSet (Prim.iterate (pass qs) (n*d) D).1 = _
  apply bounded_descent (pass qs) domainSet _ (cyclePass_subset _) _ _ _ (by simpa using (domainSet D).card_le_univ)
  intro X
  change domainSet (diagonal X (closePairs (seed qs X).1).1).1 = _
  rw [diagonal_spec,closePairs_spec,seed_network]; rfl

theorem checkTuple_agrees (qs : Vector (Constraint n d) m) (D A : Board n d Bool) (u : Fin n)
    (sub : PolyIrreducibility.Subsolver n d) (child : Board n d Bool → Prim Bool)
    (ok : ∀ X, (child X).1 = sub (network qs) (domainSet X)) :
    (checkTuple (List.finRange d) qs D A u child).1 =
      PolyCheckTuple.check sub (network qs) (domainSet D) (fun v a => (atCell A (v,a)).1) u := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkTuple,Prim.someIndex_spec,Prim.both_spec,PolyCheckTuple.check,List.any_eq_true,
    List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_iff,domain_mem]
  apply exists_congr; intro a
  apply and_congr_right; intro _
  change (child _).result = true ↔ _
  rw [ok,componentPart_spec]

theorem cutOrLinear_spec (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (cutOrLinear (prepareFibre C) D).1.view = referenceCut C (domainSet D) := by
  rw [cutOrLinear,dispatch_value,selectCut_spec,referenceCut]
  cases pick (domainSet D) (lookup C.cuts) with
  | none => rfl
  | some c => exact congrArg DomainResult.reduce (applyCut_spec D c.v c.cut)

theorem afterProjection_spec_bounded (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : Bounded qs k r) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, Bounded Q k r → (child Q X).1 = sub (network Q) (domainSet X)) :
    let X := PolyIrreducibility.filterPins sub (network qs) (domainSet D)
    (afterProjection (projectionBook k) (prepareFibre C) qs D (fun i => (b i).1) child).1.view =
      if X = domainSet D then referenceCut C (domainSet D) else .reduce X := by
  let Y := (filterProjections (projectionBook k) qs D (fun i => (b i).1) child).1
  have eqY : domainSet Y = _ := filterProjections_spec_on qs D _ sub child
    (fun mask X => ok _ X (projectedRowsAt_bounded qs D b mask))
  change DomainResult.view (n := n) (d := d) (choose (domainEq Y D) _ _).1 = _
  rw [choose_value]
  by_cases e : domainSet Y = domainSet D
  · rw [(domainEq_spec Y D).mpr e]
    simp only [↓reduceIte,ite_eq_left (eqY.symm.trans e)]
    exact cutOrLinear_spec C D
  · rw [Bool.eq_false_iff.mpr (fun a => e ((domainEq_spec Y D).mp a))]
    simp only [Bool.false_eq_true,↓reduceIte,ite_eq_right (fun h => e (eqY.trans h))]
    exact congrArg DomainResult.reduce eqY

theorem afterProjection_spec (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, (child Q X).1 = sub (network Q) (domainSet X)) :
    let X := PolyIrreducibility.filterPins sub (network qs) (domainSet D)
    (afterProjection (projectionBook k) (prepareFibre C) qs D b child).1.view =
      if X = domainSet D then referenceCut C (domainSet D) else .reduce X := by
  let r := Finset.univ.sup (fun i => (qs.get i).tuples.length)
  have cap : Bounded qs k r := fun i => ⟨b i, Finset.le_sup (f := fun j => (qs.get j).tuples.length) (Finset.mem_univ i)⟩
  exact afterProjection_spec_bounded C qs D cap sub child (fun Q X _ => ok Q X)

theorem nonlinearRound_spec_bounded (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : Bounded qs k r) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, Bounded Q k r → (child Q X).1 = sub (network Q) (domainSet X)) :
    (nonlinearRound (projectionBook k) (prepareFibre C) (List.finRange d) qs D (fun i => (b i).1) child).1.view =
      referenceStep C sub (network qs) (domainSet D) := by
  let X := (cycle qs D).1
  have eqX : domainSet X = _ := cycle_network qs D
  change DomainResult.view (n := n) (d := d) (choose (domainEq X D) _ _).1 = _
  rw [choose_value,referenceStep]
  by_cases e : domainSet X = domainSet D
  · rw [(domainEq_spec X D).mpr e,ite_eq_left (eqX.symm.trans e)]
    simp only [↓reduceIte]
    rw [choose_value,isLive_spec]
    cases locallyInhabited (network qs) (domainSet D) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [choose_value]
      by_cases tiny : PolySolve.largest (domainSet D) ≤ 1
      · rw [(isTiny_spec D).mpr tiny,ite_eq_left tiny]; rfl
      · rw [Bool.eq_false_iff.mpr (fun a => tiny ((isTiny_spec D).mp a)),ite_eq_right tiny]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [splitOrProject,dispatch_value,findRoot_spec]
        cases (List.finRange n).find? (PolyNonlinked.canSplit (network qs) (domainSet D)) with
        | none => exact afterProjection_spec_bounded C qs D b sub child ok
        | some u =>
          let A := (board n d (fun _ => Prim.ret true)).1
          have yes : (fun v a => (atCell A (v,a)).1) = (fun _ _ => true) :=
            funext (fun v => funext (fun a => at_board _ (v,a)))
          exact congrArg DomainResult.answer ((checkTuple_agrees qs D A u sub (child qs) (fun X => ok qs X b)).trans
            (congrArg (fun mask => PolyCheckTuple.check sub (network qs) (domainSet D) mask u) yes))
  · rw [Bool.eq_false_iff.mpr (fun h => e ((domainEq_spec X D).mp h)),ite_eq_right (fun h => e (eqX.trans h))]
    exact congrArg DomainResult.reduce eqX

theorem nonlinearRound_spec (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, (child Q X).1 = sub (network Q) (domainSet X)) :
    (nonlinearRound (projectionBook k) (prepareFibre C) (List.finRange d) qs D b child).1.view =
      referenceStep C sub (network qs) (domainSet D) := by
  let r := Finset.univ.sup (fun i => (qs.get i).tuples.length)
  have cap : Bounded qs k r := fun i => ⟨b i, Finset.le_sup (f := fun j => (qs.get j).tuples.length) (Finset.mem_univ i)⟩
  exact nonlinearRound_spec_bounded C qs D cap sub child (fun Q X _ => ok Q X)

private theorem choose_le (c : Prim Bool) (yes no : Unit → Prim α) {C Y N : Nat}
    (hc : c.2 ≤ C) (hy : (yes ()).2 ≤ Y) (hn : (no ()).2 ≤ N) :
    (choose c yes no).2 ≤ C+1+(Y+N) := by
  change c.steps+(Prim.branch c.result yes no).steps ≤ _
  cases c.result <;> simp only [Prim.branch] <;> omega

private theorem dispatch_le (c : Prim (Option α)) (no : Unit → Prim β) (yes : α → Prim β) {C N Y : Nat}
    (hc : c.2 ≤ C) (hn : (no ()).2 ≤ N) (hy : ∀ x, (yes x).2 ≤ Y) :
    (dispatch c no yes).2 ≤ C+1+(N+Y) := by
  change c.steps+(1+(match c.result with | none => no () | some x => yes x).steps) ≤ _
  cases c.result with
  | none => change c.steps + (1+(no ()).steps) ≤ _; omega
  | some x => have hit := hy x; change c.steps + (1+(yes x).steps) ≤ _; omega

def eqBound (n d : Nat) := 1+n*(1+d*(6+5)+5)
def tinyBound (n d : Nat) := 1+n*(1+d*(3+(1+d*(4+5))+5)+5)
def cutBound (n d : Nat) := selectBound n d + 1 + (0+(boardBound n d 6+0))
def projectedStageBound (n m d k r b : Nat) := projectionBound n m d k r b +
  (eqBound n d+1+(cutBound n d+0))
def splitStageBound (n m d k r b : Nat) := rootBound n m d k r+1+
  (projectedStageBound n m d k r b+(boardBound n d 0+
    ((2+d*(3+(componentBound n m d k r+(1+b))+6))+0)))
def roundBound (n m d k r b : Nat) := cycleBound n m d k r+
  (eqBound n d+1+((liveBound n m d k r+1+((tinyBound n d+1+(0+splitStageBound n m d k r b))+0))+0))

theorem cutOrLinear_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (cutOrLinear (prepareFibre C) D).2 ≤ cutBound n d :=
  dispatch_le _ _ _ (selectCut_cost C D) (Nat.le_refl 0)
    (fun c => Nat.add_le_add_right (applyCut_cost D c.1 c.2) 0)

theorem afterProjection_cost (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : Bounded qs k r) (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (B : Nat) (hb : ∀ Q X, (child Q X).2 ≤ B) :
    (afterProjection (projectionBook k) (prepareFibre C) qs D (fun i => (b i).1) child).2 ≤ projectedStageBound n m d k r B :=
  Nat.add_le_add (filterProjections_cost qs D b child B hb)
    (choose_le _ _ _ (domainEq_cost _ _) (cutOrLinear_cost _ _) (Nat.le_refl 0))

theorem splitOrProject_cost (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : Bounded qs k r) (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (B : Nat) (hb : ∀ Q X, (child Q X).2 ≤ B) :
    (splitOrProject (projectionBook k) (prepareFibre C) (List.finRange d) qs D (fun i => (b i).1) child).2 ≤
      splitStageBound n m d k r B := by
  apply dispatch_le _ _ _ (findRoot_cost _ _ b) (afterProjection_cost C qs D b child B hb)
  intro u
  exact Nat.add_le_add (board_cost (fun _ => Prim.ret true) 0 (fun _ => Nat.le_refl 0))
    (Nat.add_le_add_right (checkTuple_cost qs D _ u (child qs) b B (hb qs)) 0)

theorem nonlinearRound_cost (C : PolyPreprocess.Catalog d) (qs : Vector (Constraint n d) m)
    (D : Board n d Bool) (b : Bounded qs k r) (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (B : Nat) (hb : ∀ Q X, (child Q X).2 ≤ B) :
    (nonlinearRound (projectionBook k) (prepareFibre C) (List.finRange d) qs D (fun i => (b i).1) child).2 ≤
      roundBound n m d k r B := by
  apply Nat.add_le_add (cycle_cost qs D b)
  apply choose_le _ _ _ (domainEq_cost _ _) _ (Nat.le_refl 0)
  apply choose_le _ _ _ (isLive_cost _ _ b) _ (Nat.le_refl 0)
  exact choose_le _ _ _ (isTiny_cost D) (Nat.le_refl 0) (splitOrProject_cost C qs D b child B hb)

private theorem projectedStage_polynomial (d k r : Nat) {f : Nat → Nat → Nat} (h : PolyBound f) :
    PolyBound (fun n m => projectedStageBound n m d k r (f n m)) := by
  unfold projectedStageBound
  apply bound_add (projection_polynomial d k r h)
  unfold cutBound eqBound selectBound boardBound
  repeat' first | exact bound_const _ | exact bound_vars | apply bound_add | apply bound_mul

private theorem splitStage_polynomial (d k r : Nat) {f : Nat → Nat → Nat} (h : PolyBound f) :
    PolyBound (fun n m => splitStageBound n m d k r (f n m)) := by
  have root : PolyBound (fun n m => rootBound n m d k r) :=
    bound_add (bound_add (bound_const 1) (bound_mul bound_vars (bound_const 9)))
      (bound_add (bound_const 1) (bound_mul bound_vars (bound_add (split_polynomial d k r) (bound_const 4))))
  unfold splitStageBound
  apply bound_add (bound_add root (bound_const 1))
  apply bound_add (projectedStage_polynomial d k r h)
  apply bound_add
  · unfold boardBound
    repeat' first | exact bound_const _ | exact bound_vars | apply bound_add | apply bound_mul
  · exact bound_add (bound_add (bound_const 2) (bound_mul (bound_const d)
      (bound_add (bound_add (bound_const 3) (bound_add (component_polynomial d k r)
        (bound_add (bound_const 1) h))) (bound_const 6)))) (bound_const 0)

theorem fixed_round_polynomial (d k r : Nat) {f : Nat → Nat → Nat} (h : PolyBound f) :
    PolyBound (fun n m => roundBound n m d k r (f n m)) := by
  have eqn : PolyBound (fun n _ => eqBound n d) := by
    unfold eqBound
    exact bound_add (bound_const 1) (bound_mul bound_vars (bound_const _))
  have tiny : PolyBound (fun n _ => tinyBound n d) := by
    unfold tinyBound
    exact bound_add (bound_const 1) (bound_mul bound_vars (bound_const _))
  have live : PolyBound (fun n m => liveBound n m d k r) := by
    unfold liveBound
    repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | apply bound_add | apply bound_mul
  let one := bound_const 1
  let zero := bound_const 0
  exact bound_add (fixed_cycle_polynomial d k r) (bound_add (bound_add eqn one)
    (bound_add (bound_add (bound_add live one) (bound_add (bound_add (bound_add tiny one)
      (bound_add zero (splitStage_polynomial d k r h))) zero)) zero))

end ZhukCSP.Stored
