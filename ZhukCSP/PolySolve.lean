import ZhukCSP.PolyFixedExecution
import ZhukCSP.PolyInputBitCost
import ZhukCSP.M5RestrictionBridge

namespace ZhukCSP.PolySolve

open Search PolyPreprocess

/-- Decode the extensional input and run the charged solver. The second
projection records bit charges in the table-machine model. -/
def run {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T)
    (I : Instance S (Fin n)) (rows : List I.Row) : Bool × Nat :=
  let k := PolyMeter.signatureArity S
  let input := PolyMeter.readInput T rel I (PolyMeter.vocabulary S*PolyMeter.inputWord n rows.length d k) rows
  let solved := PolyMeter.measured C valid k input.1 Finset.univ
  (solved.1,input.2+solved.2)

/-- Fixed-template Boolean decision procedure. The catalog is chosen before
reading an instance. Equality and repeated coordinates use the same table
compiler as relational atoms. -/
def decide {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T)
    (I : Instance S (Fin n)) (rows : List I.Row) : Bool :=
  (run T rel C valid I rows).1

theorem decide_tables {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (I : Instance S (Fin n)) (rows : List I.Row) :
    decide T rel C valid I rows = decideTables C valid [] (compileInstance T rel I rows) Finset.univ := by
  unfold decide run; simp only [PolyMeter.input_result,PolyMeter.measured_result]

theorem decide_iff {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T)
    (I : Instance S (Fin n)) (rows : List I.Row) (covers : ∀ j, j ∈ rows) :
    decide T rel C valid I rows = true ↔ Solvable T I := by
  rw [decide_tables]
  exact (decideTables_iff C valid (Phase12Assembly.nonlinearSafeRestriction _)
    (Phase12Assembly.linearWeakeningLaw _) [] _ _ (compile_closed T rel I rows valid.poly)
    (fun _ _ _ => Finset.mem_univ _)).trans (compiled_iff T rel I rows covers)

theorem fixed_wnu_decision {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    {w : Op (Fin d) m} (poly : Poly T w) (wnu : IsWNU w) :
    ∃ C : PolyPreprocess.Catalog d, ∃ valid : C.Valid T,
      ∀ {n} (I : Instance S (Fin n)) (rows : List I.Row), (∀ j, j ∈ rows) →
        (decide T rel C valid I rows = true ↔ Solvable T I) := by
  obtain ⟨C,valid⟩ := catalog_for_wnu T poly wnu
  exact ⟨C,valid,fun I rows => decide_iff T rel C valid I rows⟩

end ZhukCSP.PolySolve
