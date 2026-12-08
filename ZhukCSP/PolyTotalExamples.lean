import ZhukCSP.PolySolve
import ZhukCSP.PolyExamples

namespace ZhukCSP.PolyExamples

open Search

/-- Read a closed list of tables as a template and an instance with one
occurrence of each relation. This uses the public relational input API. -/
def signatureOf (qs : Input n d) : Signature where
  Sym := Fin qs.length
  ar r := (qs.get r).arity

def templateOf (qs : Input n d) : Template (signatureOf qs) (Fin d) where
  rel r t := t ∈ (qs.get r).rows

abbrev rowDecision (qs : Input n d) : ∀ r, DecidablePred ((templateOf qs).rel r) :=
  fun r t => by
    change Tuple (Fin d) (qs.get r).arity at t
    change Decidable (t ∈ (qs.get r).rows)
    infer_instance

def instanceOf (qs : Input n d) : Instance (signatureOf qs) (Fin n) where
  Row := Fin qs.length
  atom r := .rel r (qs.get r).scope

def runTables (qs : Input n d) (C : PolyPreprocess.Catalog d) (cert : C.Valid (templateOf qs)) :=
  PolySolve.decide (templateOf qs) (rowDecision qs) C cert (instanceOf qs) (List.finRange qs.length)

/-- The catalog is first consulted after cycle closure and the affine
test. This executable prefix lets the kernel evaluate those branches
uniformly for every valid catalog. -/
def initialCheck (qs : Input n d) (D : State n d) : Option Bool :=
  let E := (cyclePrune (listNetwork qs) D).1
  if locallyInhabited qs E then
    if PolySolve.largest E ≤ 1 then some true else Algorithm.tryCharts qs E (PolySolve.fieldCharts [])
  else some false

theorem checked_round {qs : Input n d} {D : State n d} (C : PolyPreprocess.Catalog d)
    (cert : C.Valid (templateOf qs)) (sub : PolyIrreducibility.Subsolver n d)
    (fixed : (cyclePrune (listNetwork qs) D).1 = D) {b} (hit : initialCheck qs D = some b) :
    PolySolve.domainRound C cert sub [] qs D = .answer b := by
  simp only [initialCheck,fixed] at hit
  simp only [PolySolve.domainRound,fixed,ite_eq_right (fun h : D ≠ D => h rfl)]
  split
  next live =>
    rw [ite_eq_left live] at hit
    split
    next tiny => rw [ite_eq_left tiny] at hit; cases hit; rfl
    next large => rw [ite_eq_right large] at hit; simp [hit]
  next dead => rw [ite_eq_right dead] at hit; cases hit; rfl

theorem table_compilation (qs : Input n d) :
    compileInstance (templateOf qs) (rowDecision qs) (instanceOf qs) (List.finRange qs.length) = qs := by
  have row (r : Fin qs.length) : atomTable (templateOf qs) (rowDecision qs) ((instanceOf qs).atom r) = qs.get r := by
    change Table.mk _ _ ((Finset.univ : Finset (Tuple (Fin d) (qs.get r).arity)).filter (fun t => t ∈ (qs.get r).rows)) = qs.get r
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  change (List.finRange qs.length).map (fun j : Fin qs.length => atomTable (templateOf qs) (rowDecision qs) ((instanceOf qs).atom j)) = qs
  rw [show (fun j : Fin qs.length => atomTable (templateOf qs) (rowDecision qs) ((instanceOf qs).atom j)) = qs.get from funext row,← List.ofFn_eq_map]
  exact List.ofFn_getElem

theorem run_checked (qs : Input n d) (C : PolyPreprocess.Catalog d) (cert : C.Valid (templateOf qs))
    (someRows : qs.isEmpty = false) {b}
    (hit : initialCheck qs Finset.univ = some b) : runTables qs C cert = b := by
  let D : State n d := Finset.univ
  let E := (cyclePrune (listNetwork qs) D).1
  have pass : (cyclePrune (listNetwork qs) E).1 = E := by
    have fix : (cyclePass (listNetwork qs) E).1 = E := FiniteDescent.fixed _ (cyclePass_subset _) D
    change (FiniteDescent.run _ _ E).1 = E
    rw [FiniteDescent.run,dite_eq_left fix]
  have hits : initialCheck qs E = some b := by simpa only [initialCheck,pass] using hit
  unfold runTables
  apply (PolySolve.decide_tables (templateOf qs) (rowDecision qs) C cert (instanceOf qs) (List.finRange qs.length)).trans
  rw [table_compilation,PolySolve.decideTables,PolySolve.recurse]
  simp only [someRows,Bool.false_eq_true,ite_false]
  let sub : PolyIrreducibility.Subsolver n d := PolySolve.recurse C cert [] (PolySolve.recursionRank (PolySolve.arityOf qs) qs D)
  let step := PolySolve.domainRound C cert sub [] qs
  change PolySolve.reduceLoop step (D.card+1) D = b
  rw [PolySolve.reduceLoop]
  by_cases eqn : E = D
  · have fix : (cyclePrune (listNetwork qs) D).1 = D := eqn
    rw [show step D = .answer b from checked_round C cert sub fix hit]
  · have reduced : step D = .reduce E := by unfold step PolySolve.domainRound; exact ite_eq_left eqn
    rw [reduced]
    dsimp only
    have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨FiniteDescent.subset _ (cyclePass_subset _) D,eqn⟩ : E ⊂ D)
    cases fuel : D.card with
    | zero => omega
    | succ j => rw [PolySolve.reduceLoop,show step E = .answer b from checked_round C cert sub pass hits]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
theorem total_ternary_parity (C : PolyPreprocess.Catalog 2) (cert : C.Valid (templateOf ternaryParity)) :
    runTables ternaryParity C cert = true := by
  apply run_checked _ C cert (by decide)
  decide +kernel

set_option maxRecDepth 32768 in
theorem total_contradictory_parity (C : PolyPreprocess.Catalog 2) (cert : C.Valid (templateOf parityTables)) :
    runTables parityTables C cert = false := by
  apply run_checked _ C cert (by decide)
  decide +kernel

set_option maxRecDepth 32768 in
theorem total_mixed_residues (C : PolyPreprocess.Catalog 6) (cert : C.Valid (templateOf crtTables)) :
    runTables crtTables C cert = true := by
  apply run_checked _ C cert (by decide)
  decide +kernel

end ZhukCSP.PolyExamples
