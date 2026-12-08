import ZhukCSP.PolyCutDescent

namespace ZhukCSP.PolySolve

open Search PolyProjection PolyIrreducibility PolyPreprocess

def ClosedInput (w : Op (Fin d) m) (qs : Input n d) := ∀ q ∈ qs, q.ClosedRows (fun _ => w)

def Cap (k : Nat) (D : State n d) := ∀ v, (fibre D v).card ≤ k

theorem cap_subset {D E : State n d} (sub : E ⊆ D) {k} (cap : Cap k D) : Cap k E := fun v =>
  (Finset.card_le_card (show fibre E v ⊆ fibre D v from fun _ hb => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,sub (Finset.mem_filter.mp hb).2⟩)).trans (cap v)

theorem query_closed {qs : Input n d} {D : State n d} {w : Op (Fin d) m}
    (hw : Idempotent w) (cl : ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D) (u a) :
    ClosedInput w (query qs D u) ∧ DomainsClosed (fun _ => w) (queryDom (pairs qs D) D u a) := by
  constructor
  · intro q h; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact project_closed _ (cl _ hr) dom
  · intro v x hx
    let R := pairs qs D
    let K := keep R D u v
    have rows j : if K then ((u,a),(v,x j)) ∈ R else x j = a := (Finset.mem_filter.mp (hx j)).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    change (if K then ((u,a),(v,w x)) ∈ R else w x = a)
    by_cases h : K = true
    · rw [ite_eq_left h]
      have P := pairClose_closed (pairSeed_closed (net := listNetwork qs) (fun r => cl _ (qs.get_mem r)) dom)
        u v (fun _ => a) x (fun j => by have hh := rows j; rwa [ite_eq_left h] at hh)
      simpa only [hw a,R,pairs] using P
    · rw [ite_eq_right h]
      exact (congrArg w (funext (fun j => by have hh := rows j; rwa [ite_eq_right h] at hh))).trans (hw a)

def Progress (w : Op (Fin d) m) (D : State n d) : Action n d → Prop
  | .answer _ => True
  | .unresolved => False
  | .reduce E => E ⊂ D ∧ DomainsClosed (fun _ => w) E

/-- Completeness of the single-branch stage for domains covered by the
three nonlinear rules. The hypothesis on subcalls concerns only the
strictly smaller pin tests constructed at this root. -/
theorem pins_progress {sub : Worker n d} (hs : Correct sub) {qs : Input n d} {D : State n d}
    {w : Op (Fin d) m} (hw : SpecialWNU w) (cl : ClosedInput w qs) (dom : DomainsClosed (fun _ => w) D)
    {tab} (good : ValidTable w tab) (nl : NonlinearDomains w)
    (large : ∃ v, 1 < (fibre D v).card)
    (complete : ∀ z ∈ D, (pinTest sub qs D z).isSome = true) :
    Progress w D (afterPins sub qs D tab w) := by
  classical
  let truth : Subsolver n d := fun Q F => decide (Sat Q F)
  have spec : PinCorrect truth qs := fun _ _ _ _ => decide_eq_true_iff
  let F := D.filter (fun z => pinTest sub qs D z == some true)
  have same : F = filterPins truth qs D := by
    apply Finset.ext; rintro ⟨v,a⟩
    simp only [F,filterPins,Finset.mem_filter,beq_iff_eq]; apply and_congr_right
    intro ha
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (complete (v,a) ha)
    have iff := hs _ _ b hb
    rw [hb,Option.some.injEq]
    exact iff.trans decide_eq_true_iff.symm
  unfold afterPins; dsimp only
  rw [ite_eq_left complete]
  split
  next =>
    have H : ∀ v (x : Tuple (Fin d) m), (∀ j, (v,x j) ∈ D) → (v,w x) ∈ D := dom
    rw [ite_eq_left H]
    obtain ⟨v,hv⟩ := large
    obtain ⟨c,sel⟩ := pick_live good nl dom hv
    rw [sel]
    have cut := shrink_closed good hw dom sel
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,
      fun eqn => (Nat.ne_of_lt cut.2) (congrArg Finset.card eqn)⟩,cut.1⟩
  next ne =>
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset ..,ne⟩,
      (show DomainsClosed (fun _ => w) F from same.symm ▸ filterPins_closed spec cl dom)⟩

end ZhukCSP.PolySolve
