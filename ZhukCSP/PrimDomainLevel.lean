import ZhukCSP.PrimDomainRecursion

namespace ZhukCSP.Stored

open Search PolyPreprocess PolySolve PolyIrreducibility

/-- The fixed template supplies all three lookup tables and the tuple cap. -/
structure DomainTables (d k : Nat) where
  projection : ProjectionBook k
  fibres : LookupTree (Fin d) (FibreData d)
  colours : List (Fin d)
  tupleLimit : Nat

def DomainTables.prepare (C : PolyPreprocess.Catalog d) (k r : Nat) : DomainTables d k :=
  ⟨projectionBook k, prepareFibre C, List.finRange d, r⟩

structure Frame (n d : Nat) where
  rowCount : Nat
  rows : Vector (Constraint n d) rowCount
  dom : Board n d Bool

abbrev Residual (n d : Nat) := (Frame n d → Prim Bool) → Frame n d → Prim (Bool ⊕ Board n d Bool)
abbrev ModelResidual (n d : Nat) := Subsolver n d → Input n d → State n d → Bool ⊕ State n d

def emptyOr (qs : Vector (Constraint n d) m) (D : Board n d Bool) (next : Unit → Prim Bool) := do
  let size ← Prim.length qs
  let empty ← zeroWord size.val
  Prim.branch empty (fun _ => inhabitedBoard D) next

theorem emptyOr_value (qs : Vector (Constraint n d) m) (D : Board n d Bool) (next : Unit → Prim Bool) :
    (emptyOr qs D next).1 = if network qs = [] then emptyInput (domainSet D) else (next ()).1 := by
  have eqn : network qs = [] ↔ m = 0 := by simp [network,List.ofFn_eq_nil_iff]
  change (Prim.branch (zeroWord qs.toArray.size).1 _ _).1 = _
  rw [qs.size_toArray,if_congr eqn rfl rfl]
  cases m with
  | zero => exact inhabitedBoard_value D
  | succ j => rfl

theorem emptyOr_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (next : Unit → Prim Bool)
    (h : (next ()).2 ≤ B) : (emptyOr qs D next).2 ≤ 3+(1+n*(2+d*8+5))+B := by
  have inh := inhabitedBoard_cost D
  change 1+((zeroWord qs.toArray.size).steps+(Prim.branch (zeroWord qs.toArray.size).1 _ _).steps) ≤ _
  rw [zeroWord_cost]
  cases (zeroWord qs.toArray.size).1 <;> simp only [Prim.branch] <;> omega

/-- A successful bounded scan supplies the erased indices for the projection book. -/
def withShape (qs : Vector (Constraint n d) m) (k r : Nat) (f : Bounded qs k r → Prim Bool) :=
  Prim.seqEq (shapeCheck k r qs) fun ok eqn =>
    Prim.seq Prim.tag fun _ => if yes : ok = true then f ((shapeCheck_spec qs).mp (eqn ▸ yes))
      else Prim.ret false

theorem withShape_value (qs : Vector (Constraint n d) m) (b : Bounded qs k r) (f : Bounded qs k r → Prim Bool) :
    (withShape qs k r f).1 = (f b).1 := by
  change (if h : (shapeCheck k r qs).1 = true then f _ else Prim.ret false).1 = _
  rw [dite_eq_left ((shapeCheck_spec qs).mpr b)]

theorem withShape_cost (qs : Vector (Constraint n d) m) (f : Bounded qs k r → Prim Bool)
    (h : ∀ b, (f b).2 ≤ B) : (withShape qs k r f).2 ≤ (2+m*(6+r*4+6))+1+B := by
  have ck := shapeCheck_cost (k := k) (r := r) qs
  change (shapeCheck k r qs).steps+(1+(if h : (shapeCheck k r qs).1 = true then f _ else Prim.ret false).steps) ≤ _
  split
  next yes => have tail := h ((shapeCheck_spec qs).mp yes); omega
  next => change _+(1+0) ≤ _; omega

def frameRound (P : DomainTables d k) (child : Frame n d → Prim Bool) (q : Frame n d)
    (b : Bounded q.rows k P.tupleLimit) (D : Board n d Bool) :=
  nonlinearRound P.projection P.fibres P.colours q.rows D (fun i => (b i).1)
    (fun rs X => child ⟨q.rowCount,rs,X⟩)

def solveFrame (P : DomainTables d k) (linear : Residual n d) (child : Frame n d → Prim Bool)
    (q : Frame n d) : Prim Bool :=
  emptyOr q.rows q.dom fun _ => withShape q.rows k P.tupleLimit fun cap => do
    let size ← Prim.mul n d
    let fuel ← Prim.add size 1
    domainLoop (frameRound P child q cap) (fun D => linear child {q with dom := D}) fuel q.dom

def runLevel (P : DomainTables d k) (linear : Residual n d) (height : Nat) (q : Frame n d) : Prim Bool :=
  Prim.down (ctx := fun _ => Frame n d) (out := fun _ => Bool)
    (fun s => emptyOr s.rows s.dom (fun _ => Prim.ret false))
    (fun _ s prev => solveFrame P linear prev s) height q

def modelLevel (C : PolyPreprocess.Catalog d) (linear : ModelResidual n d) : Nat → Subsolver n d
  | 0 => fun qs D => if qs = [] then emptyInput D else false
  | j+1 => fun qs D => if qs = [] then emptyInput D else
      let child := modelLevel C linear j
      referenceLoop (referenceStep C child qs) (linear child qs) (n*d+1) D

def Agrees (child : Frame n d → Prim Bool) (sub : Subsolver n d) (k r : Nat) : Prop :=
  ∀ q, Bounded q.rows k r → (child q).1 = sub (network q.rows) (domainSet q.dom)

def ResidualAgrees (linear : Residual n d) (finish : ModelResidual n d) (k r : Nat) : Prop :=
  ∀ child sub, Agrees child sub k r → ∀ q, Bounded q.rows k r →
    (linear child q).1.map id domainSet = finish sub (network q.rows) (domainSet q.dom)

theorem runLevel_agrees (C : PolyPreprocess.Catalog d) (linear : Residual n d) (finish : ModelResidual n d)
    (law : ResidualAgrees linear finish k r) (height : Nat) :
    Agrees (runLevel (DomainTables.prepare C k r) linear height) (modelLevel C finish height) k r := by
  induction height with
  | zero => intro q _; exact emptyOr_value q.rows q.dom _
  | succ j ih =>
    intro q cap
    let P := DomainTables.prepare C k r
    let child (s : Frame n d) := Prim.call fun _ => runLevel P linear j s
    let sub := modelLevel C finish j
    have agree : Agrees child sub k r := ih
    change (emptyOr q.rows q.dom _).1 = _
    rw [emptyOr_value]
    simp only [modelLevel]
    by_cases emp : network q.rows = []
    · simp only [ite_eq_left emp]
    · simp only [ite_eq_right emp]
      rw [withShape_value q.rows (show Bounded q.rows k (DomainTables.prepare C k r).tupleLimit from cap)]
      apply domainLoop_value domainSet _ _ (referenceStep C sub (network q.rows)) (finish sub (network q.rows))
      · intro D
        have val := nonlinearRound_spec_bounded C q.rows D cap sub
          (fun rs X => child ⟨q.rowCount,rs,X⟩) (fun rs X hb => agree ⟨q.rowCount,rs,X⟩ hb)
        change ((frameRound P child q cap D).1).view = _ at val
        have mv (s : DomainResult (Board n d Bool)) : s.map domainSet = s.view := by cases s <;> rfl
        exact (mv _).trans val
      · intro D
        exact law child sub agree {q with dom := D} cap

/-- A linear step may decide or strictly shrink the board. Its proof may use
the cycle, irreducibility and catalogue facts produced by the nonlinear round. -/
def ResidualValid (C : PolyPreprocess.Catalog d) (finish : ModelResidual n d) (k : Nat) : Prop :=
  ∀ (sub : Subsolver n d) lim, ChildCorrect sub C.apply k lim → ∀ qs D,
    DomainsClosed (fun _ => C.apply) D → ClosedInput C.apply qs → PolyWeakening.ArityBound k qs →
    recursionRank k qs D ≤ lim → RoundValid C qs D .linear →
    match finish sub qs D with
    | .inl b => b = true ↔ Sat qs D
    | .inr X => X ⊂ D ∧ DomainsClosed (fun _ => C.apply) X ∧ (Sat qs X ↔ Sat qs D)

theorem modelLevel_correct {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (finish : ModelResidual n d) (law : ResidualValid C finish k) (height) :
    ChildCorrect (modelLevel C finish height) C.apply k height := by
  induction height with
  | zero =>
    intro qs D _ _ _ room
    obtain rfl : qs = [] := room.resolve_right (Nat.not_lt_zero _)
    exact emptyInput_iff D
  | succ j ih =>
    intro qs D ar cl dom room
    by_cases empty : qs = []
    · subst qs; simpa [modelLevel] using emptyInput_iff D
    have rank := Nat.le_of_lt_succ (room.resolve_left empty)
    let sub := modelLevel C finish j
    let step := referenceStep C sub qs
    let lin := finish sub qs
    suffices go : ∀ fuel E, E ⊆ D → DomainsClosed (fun _ => C.apply) E → E.card < fuel →
        (referenceLoop step lin fuel E = true ↔ Sat qs E) by
      simp only [modelLevel,ite_eq_right empty]
      exact go _ D (Finset.Subset.refl _) dom (Nat.lt_succ_of_le (by simpa using D.card_le_univ))
    intro fuel
    induction fuel with
    | zero => intro E _ _ bad; omega
    | succ j' recIH =>
      intro E smaller closed space
      have roomE := (rank_mono smaller qs k).trans rank
      have rule : RoundValid C qs E (step E) := referenceStep_valid C cert sub ih qs E closed cl ar roomE
      have next (X : State n d) (h : X ⊂ E ∧ DomainsClosed (fun _ => C.apply) X ∧ (Sat qs X ↔ Sat qs E)) :
          referenceLoop step lin j' X = true ↔ Sat qs E := by
        have lt := Finset.card_lt_card h.1
        exact (recIH X (h.1.subset.trans smaller) h.2.1 (by omega)).trans h.2.2
      rw [referenceLoop]
      cases action : step E with
      | answer b => exact (action ▸ rule : RoundValid C qs E (.answer b))
      | reduce X => exact next X (action ▸ rule : RoundValid C qs E (.reduce X))
      | linear =>
        have valid := law sub j ih qs E closed cl ar roomE (action ▸ rule)
        change (match lin E with | .inl b => _ | .inr X => _) at valid
        cases endStep : lin E with
        | inl b => rw [endStep] at valid; exact valid
        | inr X => rw [endStep] at valid; exact next X valid

end ZhukCSP.Stored
