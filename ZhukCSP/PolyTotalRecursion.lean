import ZhukCSP.PolyDomainRound

namespace ZhukCSP.PolySolve

open Search PolyPreprocess PolyIrreducibility PolyWeakening

variable {S : Signature} {T : Template S (Fin d)}

def reduceLoop (next : State n d → DecisionStep n d) : Nat → State n d → Bool
  | 0, _ => false
  | k+1, D => match next D with
    | .answer b => b
    | .reduce E => reduceLoop next k E

theorem reduceLoop_iff {w : Op (Fin d) m} {qs : Input n d} (next : State n d → DecisionStep n d)
    (D : State n d) (dom : DomainsClosed (fun _ => w) D)
    (step : ∀ E ⊆ D, DomainsClosed (fun _ => w) E → DomainValid w qs E (next E)) :
    reduceLoop next (D.card+1) D = true ↔ Sat qs D := by
  suffices loop : ∀ fuel E, E ⊆ D → DomainsClosed (fun _ => w) E → E.card < fuel →
      (reduceLoop next fuel E = true ↔ Sat qs E) from loop _ _ (Finset.Subset.refl _) dom (Nat.lt_succ_self _)
  intro fuel; induction fuel with
  | zero => intro E _ _ bad; omega
  | succ k ih =>
    intro E le closed room
    have rule := step E le closed
    rw [reduceLoop]
    cases act : next E with
    | answer b => exact (act ▸ rule : DomainValid w qs E (.answer b))
    | reduce F =>
      obtain ⟨sub,closedF,same⟩ := (act ▸ rule : DomainValid w qs E (.reduce F))
      have drop := Finset.card_lt_card sub
      exact (ih F (sub.subset.trans le) closedF (by omega)).trans same

def emptyInput (D : State n d) : Bool := decide (∀ v : Fin n, ∃ a, (v,a) ∈ D)

theorem emptyInput_iff (D : State n d) : emptyInput D = true ↔ Sat [] D := by
  rw [emptyInput,decide_eq_true_iff]
  exact ⟨fun h => ⟨fun v => (h v).choose,fun v => (h v).choose_spec,fun i => Fin.elim0 i⟩,
    fun ⟨s,dom,_⟩ v => ⟨s v,dom v⟩⟩

/-- Calls made by each round use the previous domain-size/relation-rank
level. Proper domain restrictions within a level follow one chain. -/
def recurse (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (charts : List (FieldChart (Fin n) (Fin d))) :
    Nat → Subsolver n d
  | 0 => fun qs D => qs.isEmpty && emptyInput D
  | k+1 => fun qs D => if qs.isEmpty then emptyInput D else
      reduceLoop (domainRound C valid (recurse C valid charts k) charts qs) (D.card+1) D

theorem recurse_correct (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (nl : NonlinearSafeRestriction C.apply)
    (lin : LinearWeakeningLaw C.apply) (charts : List (FieldChart (Fin n) (Fin d))) (arity fuel) :
    ChildCorrect (recurse C valid charts fuel) C.apply arity fuel := by
  induction fuel with
  | zero =>
    intro Q E _ _ _ room
    obtain rfl : Q = [] := room.resolve_right (Nat.not_lt_zero _)
    exact emptyInput_iff E
  | succ k ih =>
    intro qs D bound cl dom room
    by_cases empty : qs = []
    · subst qs; exact emptyInput_iff D
    · have rank := Nat.le_of_lt_succ (room.resolve_left empty)
      simp only [recurse,ite_eq_right (fun h => empty (List.isEmpty_iff.mp h))]
      exact reduceLoop_iff _ D dom (fun E sub domain => domainRound_valid C valid nl lin _ ih charts qs E domain
        cl bound ((rank_mono sub qs arity).trans rank))

def arityOf (qs : Input n d) := qs.foldr (fun q k => max q.arity k) 0

theorem arityOf_bound (qs : Input n d) : ArityBound (arityOf qs) qs := by
  induction qs with
  | nil => simp [ArityBound]
  | cons q qs ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_max_left .. 
    · exact (ih r tail).trans (Nat.le_max_right ..)

def decideTables (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (charts : List (FieldChart (Fin n) (Fin d)))
    (qs : Input n d) (D : State n d) : Bool :=
  recurse C valid charts (recursionRank (arityOf qs) qs D + 1) qs D

theorem decideTables_iff (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (nl : NonlinearSafeRestriction C.apply)
    (lin : LinearWeakeningLaw C.apply) (charts) (qs : Input n d) (D : State n d)
    (cl : ClosedInput C.apply qs) (dom : DomainsClosed (fun _ => C.apply) D) :
    decideTables C valid charts qs D = true ↔ Sat qs D :=
  recurse_correct C valid nl lin charts (arityOf qs) _ qs D (arityOf_bound qs) cl dom (Or.inr (Nat.lt_succ_self _))

end ZhukCSP.PolySolve
