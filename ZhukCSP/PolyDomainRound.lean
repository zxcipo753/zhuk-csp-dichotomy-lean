import ZhukCSP.PolyRecursiveQueries

namespace ZhukCSP.PolySolve

open Search PolyLaws PolyLaws.Parameters PolyPreprocess PolyProjection PolyIrreducibility PolyCheckTuple PolyWeakening
variable {S : Signature} {T : Template S (Fin d)}

def DomainValid (w : Op (Fin d) m) (qs : Input n d) (D : State n d) : DecisionStep n d → Prop
  | .answer b => b = true ↔ Sat qs D
  | .reduce E => E ⊂ D ∧ DomainsClosed (fun _ => w) E ∧ (Sat qs E ↔ Sat qs D)

theorem singleton_sat {qs : Input n d} {D : State n d} (live : locallyInhabited qs D = true)
    (tiny : largest D ≤ 1) : Sat qs D := by
  apply singleton_leaf qs D _ live
  rintro c _ ⟨⟨a,ha,hin⟩,b,hb,hout⟩
  have bound := (largest_cap D c.var).trans tiny
  have eqn := Finset.card_le_one.mp bound a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
    b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)
  exact hout (eqn ▸ hin)

def enterLinear (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (sub : Subsolver n d)
    (qs : Input n d) (D : State n d) (dom : DomainsClosed (fun _ => C.apply) D)
    (live : ∀ v, ∃ a, (v,a) ∈ D) : DecisionStep n d :=
  let cols := columnsAt C.charts D
  let ok := lookup_exact C.charts valid.coordinates dom live
  let P := initial dom cols ok
  let s : ParameterState C.apply D :=
    ⟨P,initialLayout dom cols ok,initial_scalar_ok dom cols ok valid.special.1.2.1⟩
  linearDriver sub qs (P.totalDim+1) s

def domainRound (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (sub : Subsolver n d)
    (charts : List (FieldChart (Fin n) (Fin d))) (qs : Input n d) (D : State n d) : DecisionStep n d :=
  let E := (cyclePrune (listNetwork qs) D).1
  if E ≠ D then .reduce E else
  if live : locallyInhabited qs D = true then
    if largest D ≤ 1 then .answer true else
    match Algorithm.tryCharts qs D (fieldCharts charts) with
    | some b => .answer b
    | none =>
      match (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
      | some u => .answer (check sub qs D (fun _ _ => true) u)
      | none =>
        let F := filterPins sub qs D
        if F ≠ D then .reduce F else
        match pick D (lookup C.cuts) with
        | some c => .reduce (side D c.move true)
        | none =>
          if dom : ∀ v (x : Tuple (Fin d) (C.excessArity+2)), (∀ j, (v,x j) ∈ D) → (v,C.apply x) ∈ D
          then enterLinear C valid sub qs D dom (of_decide_eq_true (Bool.and_eq_true_iff.mp live).1)
          else .answer false
  else .answer false

theorem domainRound_valid (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (nl : NonlinearSafeRestriction C.apply)
    (lin : LinearWeakeningLaw C.apply) (sub : Subsolver n d) (ok : ChildCorrect sub C.apply k lim)
    (charts) (qs : Input n d) (D : State n d) (dom : DomainsClosed (fun _ => C.apply) D)
    (cl : ClosedInput C.apply qs) (arity : ArityBound k qs) (room : recursionRank k qs D ≤ lim) :
    DomainValid C.apply qs D (domainRound C valid sub charts qs D) := by
  let hw := valid.special
  unfold domainRound; dsimp only; split
  next ne => exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨FiniteDescent.subset _ (cyclePass_subset _) _,ne⟩,
    cyclePrune_closed (fun r => cl _ (qs.get_mem r)) dom,exists_congr (cyclePrune_solution_iff _ D)⟩
  next same =>
    have cc := cyclePrune_consistent (listNetwork qs) D
    rw [Classical.not_not.mp same] at cc
    split
    next live =>
      have inhabited : ∀ v, ∃ a, (v,a) ∈ D := of_decide_eq_true (Bool.and_eq_true_iff.mp live).1
      split
      next small => exact ⟨fun _ => singleton_sat live small,fun _ => rfl⟩
      next big =>
        have gt := Nat.lt_of_not_ge big
        cases chart : Algorithm.tryCharts qs D (fieldCharts charts) with
        | some b => exact Algorithm.tryCharts_correct _ _ _ chart
        | none =>
          dsimp only
          cases root : (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
          | some u =>
            have ⟨occ,nf,nlW⟩ := PolyNonlinked.split_spec (List.find?_some root)
            have pinnedCl : DomainsClosed (fun _ => C.apply) (pinned D (fun _ _ => true)) := by simpa [pinned] using dom
            have ans := check_iff (D := D) (sub := sub) (fun _ _ => true) u nf occ (fun a ha =>
              ok qs _ arity cl (part_closed cl dom hw.1.2.1 cc ha _ pinnedCl) (Or.inr
                ((rank_drop_domain (qs := qs) arity (by omega) (part_smaller _ ha nf nlW cc.1 gt (largest_cap D))).trans_le room)))
            change check sub qs D (fun _ _ => true) u = true ↔ Sat qs D
            simpa only [pinned,Finset.filter_true] using ans
          | none =>
            dsimp only; split
            next ne =>
              have pins := projection_queries sub ok hw.1.2.1 qs arity cl dom gt room
              exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,ne⟩,filterPins_closed_at pins cl dom,
                exists_congr fun s => ⟨fun h => ⟨fun v => (Finset.mem_filter.mp (h.1 v)).1,h.2⟩,fun h =>
                  ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,(pins _ _ (h.1 v)).mpr (query_original h v)⟩,h.2⟩⟩⟩
            next equal =>
              have pins := projection_queries sub ok hw.1.2.1 qs arity cl dom gt room
              have irr := passed_irreducible qs D cc.1 inhabited (fun u a ha =>
                (pins _ _ ha).mp (Finset.mem_filter.mp ((Classical.not_not.mp equal).ge ha)).2)
              cases chosen : pick D (lookup C.cuts) with
              | some c =>
                have prem := cut_premises valid.priority hw dom cl cc irr chosen
                have back : Sat qs D → Sat qs (side D c.move true) := by
                  cases kind : c.cut.kind with
                  | binary => exact (nl.restrict qs).binary D c.move (kind ▸ prem)
                  | central => exact (nl.restrict qs).central D c.move (kind ▸ prem)
                  | pc => exact (nl.restrict qs).pc D c.move (kind ▸ prem)
                  | affine => exact ((picked chosen).2.1 kind).elim
                have shr := shrink_closed valid.priority hw dom chosen
                exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun e => (by rw [e] at shr; omega : False)⟩,
                  shr.1,fun h => (split_sat ..).mpr (Or.inl h),back⟩
              | none =>
                dsimp only
                rw [dite_eq_left (show ∀ v (x : Tuple (Fin d) (C.excessArity+2)), (∀ j, (v,x j) ∈ D) → (v,C.apply x) ∈ D from dom)]
                let P := C.parameters valid dom inhabited
                let s : ParameterState C.apply D := ⟨P,initialLayout dom _ _,initial_scalar_ok dom _ _ hw.1.2.1⟩
                have result := linearDriver_valid sub qs lin hw cl inhabited
                  (fun _ => linear_free valid.priority hw chosen dom)
                  (recursive_round sub ok hw valid.priority chosen cl arity cc.1 gt room) (P.totalDim+1) s (Nat.lt_succ_self _)
                change DomainValid C.apply qs D (linearDriver sub qs (P.totalDim+1) s)
                cases step : linearDriver sub qs (P.totalDim+1) s with
                | answer b => exact (step ▸ result : (DecisionStep.answer b).Valid qs P).trans (C.parameters_sat valid dom inhabited qs)
                | reduce E =>
                  obtain ⟨lt,closed,keep⟩ := (step ▸ result : (DecisionStep.reduce E).Valid qs P)
                  exact ⟨lt,closed,exists_congr fun s => ⟨fun h => ⟨fun v => lt.subset (h.1 v),h.2⟩,fun h => ⟨keep s h,h.2⟩⟩⟩
    next dead => exact ⟨by simp,fun h => (dead (local_of_solution h)).elim⟩

end ZhukCSP.PolySolve
