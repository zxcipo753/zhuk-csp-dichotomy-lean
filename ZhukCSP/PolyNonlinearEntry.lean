import ZhukCSP.PolyNonlinearSolve

namespace ZhukCSP.PolySolve

open Search PolyPreprocess

theorem compile_closed {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) {w : Op (Fin d) m} (poly : Poly T w) :
    ClosedInput w (compileInstance T dec I rows) := by
  intro q h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  cases I.atom j with
  | rel r scope =>
    intro x hx
    let mem (t) := @Finset.mem_filter _ (T.rel r) (dec r) Finset.univ t
    exact (mem _).mpr ⟨Finset.mem_univ _,poly r x (fun i => ((mem _).mp (hx i)).2)⟩
  | eq u v =>
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg w (funext fun i => (Finset.mem_filter.mp (hx i)).2)⟩

def decideNonlinearInstance {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) {w : Op (Fin d) m} (tab : TableOf d)
    (nl : NonlinearDomains w) := decideNonlinear tab nl (compileInstance T dec I rows) Finset.univ

theorem decideNonlinearInstance_iff {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) (covers : ∀ j, j ∈ rows)
    {w : Op (Fin d) m} (poly : Poly T w) (hw : SpecialWNU w) {tab} (good : ValidTable w tab)
    (laws : NonlinearSafeRestriction w) (nl : NonlinearDomains w) :
    decideNonlinearInstance T dec I rows tab nl = true ↔ Solvable T I :=
  (decideNonlinear_iff hw good laws nl _ _ (compile_closed T dec I rows poly)
    (fun _ _ _ => Finset.mem_univ _)).trans (compiled_iff T dec I rows covers)

/-- A single table serves every instance and every row enumeration for
this template. The table itself has at most one entry per subuniverse. -/
theorem fixed_nonlinear_solver {S : Signature} (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    {w : Op (Fin d) m} (poly : Poly T w) (hw : SpecialWNU w) (laws : NonlinearSafeRestriction w)
    (nl : NonlinearDomains w) :
    ∃ entries : List (Entry (Fin d)), entries.length ≤ 2^d ∧
      ∀ {n} (I : Instance S (Fin n)) (rows : List I.Row), (∀ j, j ∈ rows) →
        (decideNonlinearInstance T dec I rows (lookup entries) nl = true ↔ Solvable T I) := by
  obtain ⟨es,size,good⟩ := exists_catalog hw
  exact ⟨es,by simpa using size,fun I rows h => decideNonlinearInstance_iff T dec I rows h poly hw good laws nl⟩

end ZhukCSP.PolySolve
