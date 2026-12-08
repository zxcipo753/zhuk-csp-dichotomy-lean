import ZhukCSP.PrimGraph
import ZhukCSP.PolyNonlinked

namespace ZhukCSP.Stored

def occursAt (qs : Vector (Constraint n d) m) (v : Fin n) := Prim.someIndex m fun i =>
  Prim.seq (Prim.read qs i) fun q => Prim.someIndex q.arity fun j =>
    Prim.seq (Prim.read q.scope j) (Prim.equal v)

theorem occursAt_spec (qs : Vector (Constraint n d) m) (v : Fin n) :
    (occursAt qs v).1 = PolyCheckTuple.active (network qs) v := by
  apply Bool.eq_iff_iff.mpr
  rw [PolyCheckTuple.active_iff, occursAt, Prim.someIndex_spec]
  change (∃ i, (Prim.someIndex (qs.get i).arity (fun j => Prim.seq (Prim.read (qs.get i).scope j) (Prim.equal v))).1 = true) ↔ _
  simp only [Prim.someIndex_spec]
  change (∃ (i : Fin m) (j : Fin (qs.get i).arity), (Prim.equal v ((qs.get i).scope.get j)).1 = true) ↔ _
  simp only [Prim.equal_spec]
  exact (exists_row qs (fun q => ∃ j, v = q.scope j)).trans
    ⟨fun ⟨i,j,h⟩ => ⟨i,j,h.symm⟩,fun ⟨i,j,h⟩ => ⟨i,j,h.symm⟩⟩

def findStored (p : α → Prim Bool) : List α → Prim (Option α) :=
  Prim.listRec (fun _ => Prim.ret none) fun x next => do
    let b ← Prim.call fun _ => p x
    Prim.branch b (fun _ => Prim.ret (some x)) next

theorem findStored_result (p : α → Prim Bool) (xs : List α) :
    (findStored p xs).1 = xs.find? (fun a => (p a).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Prim.branch (p x).1 _ _).1 = _
    cases e : (p x).1 <;> simp [List.find?,e, Prim.branch, Prim.call, Prim.ret]; exact ih

theorem findStored_cost (p : α → Prim Bool) (xs : List α) (B) (hb : ∀ a, (p a).2 ≤ B) :
    (findStored p xs).2 ≤ 1+xs.length*(B+4) := by
  induction xs with
  | nil => simp [findStored, Prim.listRec, Prim.ret]
  | cons x xs ih =>
    have cur := hb x
    change 1+((1+(p x).steps)+(Prim.branch (p x).1 _ _).steps) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    cases (p x).1 with
    | false =>
      change 1+((1+(p x).steps)+(1+(1+(findStored p xs).steps))) ≤ _
      omega
    | true =>
      change 1+((1+(p x).steps)+(1+0)) ≤ _
      omega

def intersect (D A : Board n d Bool) := board n d fun z => Prim.both (atCell D z) (fun _ => atCell A z)

theorem intersect_spec (D A : Board n d Bool) :
    domainSet (intersect D A).1 = PolyCheckTuple.pinned (domainSet D) (fun v a => (atCell A (v,a)).1) := by
  ext z
  rw [domain_mem,intersect,at_board,Prim.both_spec,PolyCheckTuple.pinned,Finset.mem_filter,domain_mem]

def hasColour (D : Board n d Bool) (v : Fin n) (a : Fin d) := atCell D (v,a)

/-- The order of carrier values is part of the fixed template. Isolated
variables retain their first permitted value, as in the reference component split. -/
def memberOfPart (colours : List (Fin d)) (E X : Board n d Bool) (active : Vector Bool n) (z : Point n d) :=
  Prim.both (atCell E z) fun _ => do
    let occurs ← Prim.read active z.1
    Prim.branch occurs (fun _ => flipped (atCell X z)) fun _ => do
      let answer ← findStored (hasColour E z.1) colours
      let _ ← Prim.tag
      match answer with
      | none => Prim.ret false
      | some v => Prim.equal v z.2

def componentPart (colours : List (Fin d)) (qs : Vector (Constraint n d) m)
    (D allow : Board n d Bool) (root : Point n d) := do
  let X ← flood qs D root
  let E ← intersect D allow
  let active ← Prim.tabulate n (occursAt qs)
  board n d (memberOfPart colours E X active)

private theorem memberOfPart_spec (E X : Board n d Bool) (active : Vector Bool n) (z : Point n d) :
    (memberOfPart (List.finRange d) E X active z).1 = true ↔
      z ∈ domainSet E ∧ (if active.get z.1 then z ∉ domainSet X
      else PolyCheckTuple.idleValue (domainSet E) z.1 = some z.2) := by
  rw [memberOfPart,Prim.both_spec,domain_mem]
  apply and_congr_right
  intro _
  change (Prim.branch (active.get z.1) _ _).1 = true ↔ _
  cases e : active.get z.1 with
  | true => simp [Prim.branch, flipped_spec]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let vals := List.finRange d
    have same : (findStored (hasColour E z.1) vals).1 = PolyCheckTuple.idleValue (domainSet E) z.1 := by
      rw [findStored_result, PolyCheckTuple.idleValue]
      congr 1
      funext a
      apply Bool.eq_iff_iff.mpr
      simp [hasColour]
    change (match (findStored (hasColour E z.1) vals).1 with
      | none => Prim.ret false | some v => Prim.equal v z.2).1 = true ↔ _
    rw [same]
    cases PolyCheckTuple.idleValue (domainSet E) z.1 <;> simp [Prim.ret,Prim.equal_spec]

theorem componentPart_spec (qs : Vector (Constraint n d) m) (D A : Board n d Bool) (root : Point n d) :
    domainSet (componentPart (List.finRange d) qs D A root).1 =
      PolyCheckTuple.part (network qs) (domainSet D) (fun v a => (atCell A (v,a)).1) root := by
  let X := (flood qs D root).1
  let E := (intersect D A).1
  let active := (Prim.tabulate n (occursAt qs)).1
  have eqE := intersect_spec D A
  have eqX := flood_spec qs D root
  change domainSet (board n d (memberOfPart _ E X active)).1 = _
  ext z
  rw [domain_mem,at_board,memberOfPart_spec,PolyCheckTuple.part,Finset.mem_filter]
  change (_ ∧ (if (Prim.tabulate n (occursAt qs)).1.get z.1 then _ else _)) ↔ _
  rw [Prim.tabulate_get, occursAt_spec]
  change domainSet E = _ at eqE
  change domainSet X = _ at eqX
  rw [eqE,eqX]

def reachableSplit (qs : Vector (Constraint n d) m) (D : Board n d Bool) (u : Fin n) :=
  Prim.both (occursAt qs u) fun _ => Prim.someIndex d fun a =>
    Prim.both (atCell D (u,a)) fun _ => do
      let X ← flood qs D (u,a)
      Prim.both (Prim.someIndex d (fun b => Prim.both (atCell D (u,b)) (fun _ => atCell X (u,b)))) fun _ =>
        Prim.every n fun v => Prim.whenTrue (occursAt qs v) fun _ =>
          Prim.someIndex d fun b => Prim.both (atCell D (v,b)) (fun _ => flipped (atCell X (v,b)))

theorem reachableSplit_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) (u : Fin n) :
    (reachableSplit qs D u).1 = PolyNonlinked.canSplit (network qs) (domainSet D) u := by
  apply Bool.eq_iff_iff.mpr
  simp only [reachableSplit,Prim.both_spec,occursAt_spec,PolyNonlinked.canSplit,Bool.and_eq_true,
    decide_eq_true_iff,Prim.someIndex_spec]
  apply and_congr_right
  intro _
  apply exists_congr
  intro a
  simp only [domain_mem]
  apply and_congr_right
  intro _
  change (Prim.both _ _).1 = true ↔ _
  simp only [Prim.both_spec,Prim.someIndex_spec,Prim.every_spec,Prim.whenTrue_spec,flipped_spec,occursAt_spec,
    ← domain_mem, flood_spec]

/-- The subsolver is invoked on the materialized domain after the component search and pins. -/
def checkTuple (colours : List (Fin d)) (qs : Vector (Constraint n d) m) (D A : Board n d Bool)
    (u : Fin n) (child : Board n d Bool → Prim Bool) := Prim.someIndex d fun a =>
  Prim.both (atCell D (u,a)) fun _ => do
    let X ← componentPart colours qs D A (u,a)
    Prim.call fun _ => child X

theorem checkTuple_correct (qs : Vector (Constraint n d) m) (D A : Board n d Bool)
    (u : Fin n) (child : Board n d Bool → Prim Bool)
    (nf : ¬ Fragmented (listNetwork (network qs))) (ou : Occurs (listNetwork (network qs)) u)
    (hc : ∀ X, (child X).1 = true ↔ Search.Sat (network qs) (domainSet X)) :
    (checkTuple (List.finRange d) qs D A u child).1 = true ↔
    Search.Sat (network qs) (PolyCheckTuple.pinned (domainSet D) (fun v a => (atCell A (v,a)).1)) := by
  classical
  let sub : PolyIrreducibility.Subsolver n d := fun input dom => decide (Search.Sat input dom)
  rw [← PolyCheckTuple.check_iff (sub := sub) _ u nf ou (fun _ _ => decide_eq_true_iff)]
  simp only [checkTuple,Prim.someIndex_spec,Prim.both_spec,PolyCheckTuple.check,List.any_eq_true,
    List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_iff,domain_mem]
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  exact (hc _).trans (by rw [componentPart_spec]; exact decide_eq_true_iff.symm)

def occursBound (m k : Nat) := 2+m*(1+(2+k*8)+6)

theorem occursAt_cost (qs : Vector (Constraint n d) m) (v : Fin n) (b : Bounded qs k r) :
    (occursAt qs v).2 ≤ occursBound m k := by
  apply Prim.someIndex_cost
  intro i
  let q := qs.get i
  have inner := Prim.someIndex_cost (fun j => Prim.seq (Prim.read q.scope j) (Prim.equal v)) 2 (fun _ => Nat.le_refl 2)
  change 1+(Prim.someIndex q.arity _).steps ≤ _
  exact Nat.add_le_add_left (inner.trans (Nat.add_le_add_left (Nat.mul_le_mul_right 8 (b i).1) 2)) 1

theorem memberOfPart_cost (colours : List (Fin d)) (E X : Board n d Bool) (active : Vector Bool n) (z : Point n d) :
    (memberOfPart colours E X active z).2 ≤ 8+(1+colours.length*6) := by
  apply (Prim.both_cost _ _).trans
  let test := findStored (hasColour E z.1) colours
  have bound : test.steps ≤ 1+colours.length*6 := findStored_cost _ _ 2 (fun _ => Nat.le_refl 2)
  change 3+(1+(Prim.branch (active.get z.1) _ _).steps) ≤ _
  cases active.get z.1 with
  | true => change 3+(1+(1+3)) ≤ _; omega
  | false =>
    change 3+(1+(1+(test.steps+(1+(match test.result with | none => Prim.ret false | some a => Prim.equal a z.2).steps)))) ≤ _
    cases test.result <;> simp only [Prim.ret,Prim.equal] <;> omega

def componentBound (n m d k r : Nat) := floodBound n m d k r +
  (boardBound n d 5 + ((2+n*(occursBound m k+5)) + boardBound n d (8+(1+d*6))))

theorem componentPart_cost (qs : Vector (Constraint n d) m) (D A : Board n d Bool) (root : Point n d)
    (b : Bounded qs k r) : (componentPart (List.finRange d) qs D A root).2 ≤ componentBound n m d k r := by
  let X := (flood qs D root).1
  let E := (intersect D A).1
  let act := (Prim.tabulate n (occursAt qs)).1
  have cut : (intersect D A).2 ≤ boardBound n d 5 := board_cost _ _ (fun _ => Prim.both_cost ..)
  have cells : (board n d (memberOfPart (List.finRange d) E X act)).2 ≤ boardBound n d (8+(1+d*6)) := by
    apply board_cost
    exact fun z => by simpa only [List.length_finRange] using memberOfPart_cost (List.finRange d) E X act z
  exact Nat.add_le_add (flood_cost _ _ _ b) (Nat.add_le_add cut
    (Nat.add_le_add (Prim.tabulate_cost _ _ (fun v => occursAt_cost _ v b)) cells))

theorem component_polynomial (d k r : Nat) : PolyBound (fun n m => componentBound n m d k r) := by
  unfold componentBound occursBound floodBound adjBound floodPassBound boardBound
  repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | apply bound_add | apply bound_mul

def splitBound (n m d k r : Nat) :=
  occursBound m k + 1 + (2+d*(3 + (floodBound n m d k r +
    ((2+d*(5+6))+1+(1+n*(occursBound m k+1+(2+d*(6+6))+5)))) +6))

theorem reachableSplit_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (u : Fin n)
    (b : Bounded qs k r) : (reachableSplit qs D u).2 ≤ splitBound n m d k r := by
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add (Nat.add_le_add_right (occursAt_cost _ _ b) 1)
  apply Prim.someIndex_cost
  intro a
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Nat.add_le_add (flood_cost _ _ _ b)
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Prim.someIndex_cost
    exact fun _ => Prim.both_cost .. 
  · apply Prim.every_cost
    intro v
    apply (Prim.whenTrue_cost _ _).trans
    apply Nat.add_le_add (Nat.add_le_add_right (occursAt_cost _ _ b) 1)
    apply Prim.someIndex_cost
    exact fun _ => Prim.both_cost ..

theorem split_polynomial (d k r : Nat) : PolyBound (fun n m => splitBound n m d k r) := by
  unfold splitBound occursBound floodBound adjBound floodPassBound boardBound
  repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | apply bound_add | apply bound_mul

theorem checkTuple_cost (qs : Vector (Constraint n d) m) (D A : Board n d Bool)
    (u : Fin n) (child : Board n d Bool → Prim Bool) (b : Bounded qs k r) (childBound : Nat)
    (h : ∀ X, (child X).2 ≤ childBound) :
    (checkTuple (List.finRange d) qs D A u child).2 ≤ 2+d*(3+(componentBound n m d k r+(1+childBound))+6) := by
  apply Prim.someIndex_cost
  intro a
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  exact Nat.add_le_add (componentPart_cost _ _ _ _ b) (Nat.add_le_add_left (h _) 1)

end ZhukCSP.Stored
