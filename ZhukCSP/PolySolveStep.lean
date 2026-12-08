import ZhukCSP.PolyCatalogCuts
import ZhukCSP.PolyRestrictionLaws
import ZhukCSP.PolyCheckTuple

namespace ZhukCSP.PolySolve

open Search PolyPreprocess PolyProjection PolyIrreducibility

abbrev Worker (n d : Nat) := Input n d → State n d → Option Bool
abbrev TableOf (d : Nat) := Finset (Fin d) → Option (DomainCut (Fin d))

def Correct (f : Worker n d) := ∀ qs D b, f qs D = some b → (b = true ↔ Sat qs D)

inductive Action (n d : Nat) where
  | answer (value : Bool)
  | reduce (D : State n d)
  | unresolved

def Action.Valid (qs : Input n d) (D : State n d) : Action n d → Prop
  | .answer b => b = true ↔ Sat qs D
  | .reduce E => Sat qs E ↔ Sat qs D
  | .unresolved => True

def pinTest (sub : Worker n d) (qs : Input n d) (D : State n d) :=
  let R := pairs qs D
  fun z : Fin n × Fin d => sub (qs.map (fun q => project q D (keep R D z.1))) (queryDom R D z.1 z.2)

def afterPins (sub : Worker n d) (qs : Input n d) (D : State n d) (tab : TableOf d)
    (w : Op (Fin d) m) : Action n d :=
  let test := pinTest sub qs D
  if ∀ z ∈ D, (test z).isSome = true then
    let E := D.filter (fun z => test z == some true)
    if E = D then
      if ∀ v (x : Tuple (Fin d) m), (∀ j, (v,x j) ∈ D) → (v,w x) ∈ D then
        match pick D tab with
        | some c => .reduce (side D c.move true)
        | none => .unresolved
      else .unresolved
    else .reduce E
  else .unresolved

theorem afterPins_valid {sub : Worker n d} (hs : Correct sub) (qs : Input n d) (D : State n d)
    {tab : TableOf d} {w : Op (Fin d) m} (good : ValidTable w tab) (hw : SpecialWNU w)
    (laws : NonlinearSafeRestriction w) (cl : ∀ q ∈ qs, q.ClosedRows (fun _ => w))
    (live : locallyInhabited qs D = true) (cc : CycleConsistent (listNetwork qs) D) :
    Action.Valid qs D (afterPins sub qs D tab w) := by
  unfold afterPins; dsimp only
  split
  next known =>
    have spec (u a) (ha : (u,a) ∈ D) :
        pinTest sub qs D (u,a) = some true ↔ Sat (query qs D u) (queryDom (pairs qs D) D u a) := by
      obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (known (u,a) ha)
      have iff := hs _ _ b hb
      rw [hb]; simp only [Option.some.injEq]; exact iff
    split
    next same =>
      have ok : Passed qs D := fun u a ha => (spec u a ha).mp
        (beq_iff_eq.mp (Finset.mem_filter.mp (same.ge ha)).2)
      split
      next closed =>
        cases sel : pick D tab with
        | none => trivial
        | some c =>
          have irr := passed_irreducible qs D cc.1 (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1) ok
          have prem := cut_premises good hw closed cl cc irr sel
          have L := laws.restrict qs
          have back : Sat qs D → Sat qs (side D c.move true) := by
            cases eqn : c.cut.kind with
            | binary => exact L.binary D c.move (eqn ▸ prem)
            | central => exact L.central D c.move (eqn ▸ prem)
            | pc => exact L.pc D c.move (eqn ▸ prem)
            | affine => exact ((picked sel).2.1 eqn).elim
          exact ⟨fun h => (split_sat ..).mpr (Or.inl h),back⟩
      next => trivial
    next =>
      apply exists_congr; intro s
      exact ⟨fun h => ⟨fun v => (Finset.mem_filter.mp (h.1 v)).1,h.2⟩,fun h =>
        ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,beq_iff_eq.mpr ((spec _ _ (h.1 v)).mpr
          (query_original h v))⟩,h.2⟩⟩
  next => trivial

/-- Prime carriers have a canonical residue labelling. The table saturation
and affine-closure checks certify each use of this labelling. -/
def fieldCharts (charts : List (FieldChart (Fin n) (Fin d))) : List (FieldChart (Fin n) (Fin d)) :=
  if hp : d.Prime then charts ++ [⟨d,⟨hp⟩,fun _ a => a.val⟩] else charts

def step (sub : Worker n d) (qs : Input n d) (D : State n d) (tab : TableOf d)
    (w : Op (Fin d) m) (charts : List (FieldChart (Fin n) (Fin d))) : Action n d :=
  let E := (cyclePrune (listNetwork qs) D).1
  if !locallyInhabited qs E then .answer false
  else if (select E (singles n d)).isNone then .answer true
  else match Algorithm.tryCharts qs E (fieldCharts charts) with
    | some b => .answer b
    | none => afterPins sub qs E tab w

theorem step_valid {sub : Worker n d} (hs : Correct sub) (qs : Input n d) (D : State n d)
    {tab : TableOf d} {w : Op (Fin d) m} (good : ValidTable w tab) (hw : SpecialWNU w)
    (laws : NonlinearSafeRestriction w) (cl : ∀ q ∈ qs, q.ClosedRows (fun _ => w)) (charts) :
    Action.Valid qs D (step sub qs D tab w charts) := by
  let E := (cyclePrune (listNetwork qs) D).1
  have same : Sat qs E ↔ Sat qs D := exists_congr (cyclePrune_solution_iff _ D)
  have transport (a : Action n d) : a.Valid qs E → a.Valid qs D := by
    cases a with
    | unresolved => exact id
    | answer _ | reduce _ => exact fun h => h.trans same
  apply transport
  unfold step; dsimp only
  split
  next no =>
    refine ⟨by simp,fun sat => ?_⟩
    have h := local_of_solution sat
    change (!locallyInhabited qs E) = true at no
    simp [h] at no
  next yes =>
    have live : locallyInhabited qs E = true := by simpa using yes
    split
    next stop => exact ⟨fun _ => singleton_leaf qs E (select_none E _ (Option.isNone_iff_eq_none.mp stop)) live,fun _ => rfl⟩
    next =>
      cases eqn : Algorithm.tryCharts qs E (fieldCharts charts) with
      | some b => exact Algorithm.tryCharts_correct qs E (fieldCharts charts) eqn
      | none => exact afterPins_valid hs qs E good hw laws cl live (cyclePrune_consistent ..)

end ZhukCSP.PolySolve
