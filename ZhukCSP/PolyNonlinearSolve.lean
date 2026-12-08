import ZhukCSP.PolyPinProgress

namespace ZhukCSP.PolySolve

open Search PolyPreprocess PolyProjection PolyIrreducibility

def SmallerTotal (sub : Worker n d) (w : Op (Fin d) m) (k : Nat) :=
  ∀ qs D, ClosedInput w qs → DomainsClosed (fun _ => w) D →
    1 < k → (∀ v, (fibre D v).card < k) → (sub qs D).isSome = true

theorem step_progress {sub : Worker n d} (hs : Correct sub) {w : Op (Fin d) m} {k : Nat}
    (smaller : SmallerTotal sub w k) (hw : SpecialWNU w) {tab} (good : ValidTable w tab)
    (nl : NonlinearDomains w) {qs : Input n d} (cl : ClosedInput w qs)
    {D : State n d} (dom : DomainsClosed (fun _ => w) D) (cap : Cap k D) (charts) :
    Progress w D (step sub qs D tab w charts) := by
  let E := (cyclePrune (listNetwork qs) D).1
  have le : E ⊆ D := FiniteDescent.subset _ (cyclePass_subset _) D
  have ce := cap_subset le cap
  have de : DomainsClosed (fun _ => w) E := cyclePrune_closed (fun r => cl _ (qs.get_mem r)) dom
  unfold step; dsimp only
  split
  next => trivial
  next =>
    split
    next => trivial
    next move =>
      cases eqn : Algorithm.tryCharts qs E (fieldCharts charts) with
      | some => trivial
      | none =>
        obtain ⟨⟨c,hc⟩,_⟩ := Option.isSome_iff_exists.mp
          (show (select E (singles n d)).isSome = true by exact Option.isSome_iff_ne_none.mpr (by simpa [E] using move))
        obtain ⟨a,ha,ina⟩ := hc.1
        obtain ⟨b,hb,out⟩ := hc.2
        have big : 1 < (fibre E c.var).card := Finset.one_lt_card.mpr
          ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,
            fun e => out (e ▸ ina)⟩
        have large := big.trans_le (ce c.var)
        have pp := pins_progress hs hw cl de good nl ⟨c.var,big⟩ (fun z hz => by
          have child := query_closed hw.1.2.1 cl de z.1 z.2
          exact smaller _ _ child.1 child.2 large (query_smaller qs E hz large ce))
        change Progress w D (afterPins sub qs E tab w)
        cases e : afterPins sub qs E tab w with
        | answer => trivial
        | unresolved => rw [e] at pp; exact pp
        | reduce F =>
          obtain ⟨strict,closed⟩ := (e ▸ pp : Progress w E (.reduce F))
          exact ⟨strict.trans_le le,closed⟩

theorem withComponents_progress {w : Op (Fin d) m} {D : State n d} {a : Action n d}
    (sub : Worker n d) (qs : Input n d) (h : Progress w D a) : Progress w D (withComponents sub qs D a) := by
  cases a with
  | answer | reduce => exact h
  | unresolved => exact (show False from h).elim

theorem loop_total {w : Op (Fin d) m} {next : State n d → Action n d} {k : Nat}
    (more : ∀ D, DomainsClosed (fun _ => w) D → Cap k D → Progress w D (next D))
    (fuel) {D} (dom : DomainsClosed (fun _ => w) D) (cap : Cap k D) (room : D.card < fuel) :
    (loop next fuel D).isSome = true := by
  induction fuel generalizing D with
  | zero => omega
  | succ fuel ih =>
    have prog := more D dom cap
    cases e : next D with
    | answer => simp [loop,e]
    | unresolved => rw [e] at prog; exact (show False from prog).elim
    | reduce F =>
      obtain ⟨sub,cl⟩ := (e ▸ prog : Progress w D (.reduce F))
      have lt := Finset.card_lt_card sub
      rw [loop,e]; exact ih cl (cap_subset sub.subset cap) (by omega)

theorem nonlinear_total {w : Op (Fin d) m} (hw : SpecialWNU w) {tab} (good : ValidTable w tab)
    (laws : NonlinearSafeRestriction w) (nl : NonlinearDomains w) (charts) (k : Nat)
    (qs : Input n d) (D : State n d) (cl : ClosedInput w qs)
    (dom : DomainsClosed (fun _ => w) D) (cap : Cap k D) :
    (search tab w charts (k+1) qs D).isSome = true := by
  have allTest {Q : Input n d} (cls : ClosedInput w Q) : Q.all (closedTest w) = true :=
    List.all_eq_true.mpr (fun q h => by unfold closedTest; apply decide_eq_true; exact cls q h)
  induction k generalizing qs D with
  | zero =>
    have smaller : SmallerTotal (search tab w charts 0) w 0 := by intro _ _ _ _ bad; omega
    unfold search layer
    rw [ite_eq_left (allTest cl)]
    exact loop_total (fun _ c b => withComponents_progress _ _ (step_progress (search_correct good hw laws charts 0) smaller hw good nl cl c b charts))
      _ dom cap (Nat.lt_succ_self _)
  | succ k ih =>
    have smaller : SmallerTotal (search tab w charts (k+1)) w (k+1) :=
      fun Q F cls dc _ lc => ih Q F cls dc (fun v => Nat.le_of_lt_succ (lc v))
    change (layer _ _ _ _ qs D).isSome = true
    unfold layer
    rw [ite_eq_left (allTest cl)]
    exact loop_total (fun _ c b => withComponents_progress _ _ (step_progress (search_correct good hw laws charts _) smaller hw good nl cl c b charts))
      _ dom cap (Nat.lt_succ_self _)

def decideNonlinear {w : Op (Fin d) m} (tab : TableOf d) (_ : NonlinearDomains w)
    (qs : Input n d) (D : State n d) : Bool := (search tab w [] (d+1) qs D).getD false

theorem decideNonlinear_iff {w : Op (Fin d) m} (hw : SpecialWNU w) {tab} (good : ValidTable w tab)
    (laws : NonlinearSafeRestriction w) (nl : NonlinearDomains w) (qs : Input n d) (D : State n d)
    (cl : ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D) :
    decideNonlinear tab nl qs D = true ↔ Sat qs D := by
  have total := nonlinear_total hw good laws nl [] d qs D cl dom
    (fun v => by simpa using (fibre D v).card_le_univ)
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp total
  rw [decideNonlinear,hb]; exact search_correct good hw laws [] _ qs D b hb

end ZhukCSP.PolySolve
