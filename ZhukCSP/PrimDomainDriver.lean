import ZhukCSP.PrimDomainRound

namespace ZhukCSP.Stored
open Search PolyPreprocess
open PolySolve PolyIrreducibility PolyCheckTuple PolyProjection PolyWeakening

/-- At entry to the linear phase the network is live, cycle consistent and
irreducible. The catalogue has exhausted its three nonlinear kinds. -/
def RoundValid (C : PolyPreprocess.Catalog d) (qs : Input n d) (D : State n d) : DomainResult (State n d) → Prop
  | .answer b => b = true ↔ Sat qs D
  | .reduce X => X ⊂ D ∧ DomainsClosed (fun _ => C.apply) X ∧ (Sat qs X ↔ Sat qs D)
  | .linear => CycleConsistent (listNetwork qs) D ∧ Irreducible (listNetwork qs) D ∧
      (∀ v, ∃ a, (v,a) ∈ D) ∧ 1 < largest D ∧ pick D (lookup C.cuts) = none

theorem referenceStep_valid {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (sub : Subsolver n d) (ok : ChildCorrect sub C.apply k lim) (qs : Input n d) (D : State n d)
    (dom : DomainsClosed (fun _ => C.apply) D) (cl : ClosedInput C.apply qs) (arity : ArityBound k qs)
    (room : recursionRank k qs D ≤ lim) : RoundValid C qs D (referenceStep C sub qs D) := by
  let hw := cert.special
  let X := (cyclePrune (listNetwork qs) D).1
  unfold referenceStep
  dsimp only
  by_cases same : X = D
  · rw [ite_eq_left same]
    have cc : CycleConsistent (listNetwork qs) D := same ▸ cyclePrune_consistent (listNetwork qs) D
    by_cases live : locallyInhabited qs D = true
    · rw [ite_eq_left live]
      have inhabited := of_decide_eq_true (Bool.and_eq_true_iff.mp live).1
      by_cases tiny : largest D ≤ 1
      · rw [ite_eq_left tiny]
        exact ⟨fun _ => singleton_sat live tiny, fun _ => rfl⟩
      · rw [ite_eq_right tiny]
        have gt := Nat.lt_of_not_ge tiny
        cases root : (List.finRange n).find? (PolyNonlinked.canSplit qs D) with
        | some u =>
          obtain ⟨occ,nf,nl⟩ := PolyNonlinked.split_spec (List.find?_some root)
          have dc : DomainsClosed (fun _ => C.apply) (pinned D (fun _ _ => true)) := by simpa [pinned] using dom
          have ans := check_iff (D := D) (sub := sub) (fun _ _ => true) u nf occ (fun a ha =>
            ok qs _ arity cl (part_closed cl dom hw.1.2.1 cc ha _ dc) (Or.inr
              ((rank_drop_domain (qs := qs) arity (by omega) (part_smaller _ ha nf nl cc.1 gt (largest_cap D))).trans_le room)))
          change check sub qs D (fun _ _ => true) u = true ↔ Sat qs D
          simpa only [pinned,Finset.filter_true] using ans
        | none =>
          have pins := projection_queries sub ok hw.1.2.1 qs arity cl dom gt room
          by_cases fixed : filterPins sub qs D = D
          · rw [ite_eq_left fixed]
            have irr := passed_irreducible qs D cc.1 inhabited (fun u a ha =>
              (pins _ _ ha).mp (Finset.mem_filter.mp (fixed.ge ha)).2)
            unfold referenceCut
            cases chosen : pick D (lookup C.cuts) with
            | none => exact ⟨cc,irr,inhabited,gt,chosen⟩
            | some c =>
              have prem := cut_premises cert.priority hw dom cl cc irr chosen
              have laws := (Phase12Assembly.nonlinearSafeRestriction C.apply).restrict qs
              have back : Sat qs D → Sat qs (side D c.move true) := by
                cases kind : c.cut.kind with
                | binary => exact laws.binary D c.move (kind ▸ prem)
                | central => exact laws.central D c.move (kind ▸ prem)
                | pc => exact laws.pc D c.move (kind ▸ prem)
                | affine => exact ((picked chosen).2.1 kind).elim
              have shr := shrink_closed cert.priority hw dom chosen
              exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fun e => (by rw [e] at shr; omega : False)⟩,
                shr.1,fun h => (split_sat ..).mpr (Or.inl h),back⟩
          · rw [ite_eq_right fixed]
            exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,fixed⟩,filterPins_closed_at pins cl dom,
              exists_congr fun s => ⟨fun h => ⟨fun v => (Finset.mem_filter.mp (h.1 v)).1,h.2⟩,fun h =>
                ⟨fun v => Finset.mem_filter.mpr ⟨h.1 v,(pins _ _ (h.1 v)).mpr (query_original h v)⟩,h.2⟩⟩⟩
    · rw [ite_eq_right live]
      exact ⟨by simp,fun h => (live (local_of_solution h)).elim⟩
  · rw [ite_eq_right same]
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨FiniteDescent.subset _ (cyclePass_subset _) _,same⟩,
      cyclePrune_closed (fun r => cl _ (qs.get_mem r)) dom,exists_congr (cyclePrune_solution_iff _ D)⟩

theorem nonlinearRound_valid {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : ∀ i, (qs.get i).arity ≤ k)
    (sub : Subsolver n d) (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (agrees : ∀ Q X, (child Q X).1 = sub (network Q) (domainSet X))
    (ok : ChildCorrect sub C.apply k lim) (dom : DomainsClosed (fun _ => C.apply) (domainSet D))
    (cl : ClosedInput C.apply (network qs))
    (room : recursionRank k (network qs) (domainSet D) ≤ lim) :
    RoundValid C (network qs) (domainSet D)
      (nonlinearRound (projectionBook k) (prepareFibre C) (List.finRange d) qs D b child).1.view := by
  rw [nonlinearRound_spec _ _ _ _ sub _ agrees]
  apply referenceStep_valid C cert sub ok _ _ dom cl _ room
  intro q hq
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
  exact b i

end ZhukCSP.Stored
