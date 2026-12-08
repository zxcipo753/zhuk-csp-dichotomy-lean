import ZhukCSP.PolyParameterCut

namespace ZhukCSP.PolyWeakening

open Search PolyComponents PolyProjection PolyIrreducibility

def regularTest (sub : Subsolver n d) (w : Op (Fin d) m) (W : Input n d) (D : State n d) : Bool :=
  (cyclePrune (listNetwork W) D).1 == D &&
  decide (∀ v, ∃ a, (v,a) ∈ D) &&
  decide (∀ z ∈ D, sub (query W D z.1) (queryDom (pairs W D) D z.1 z.2) = true) &&
  decide (∀ v, PolyCheckTuple.active W v = true → ∀ a b, (v,a) ∈ D → (v,b) ∈ D →
    (v,b) ∉ (outside W D (v,a)).1) &&
  checkEvery sub w W D == D

/-- The checks on a crucial network use pins of a projected or weakened
instance. Reachability is in the value graph of the crucial network itself. -/
theorem regularTest_spec {w : Op (Fin d) m} {D : State n d} (P : PolyLaws.Parameters w D) (hw : SpecialWNU w)
    (free : ∀ v, BinaryFree (singleAlg (PolyLaws.domainOp P.closed v)) ∧ CenterFree (PolyLaws.domainOp P.closed v))
    (W : Input n d) (cl : PolySolve.ClosedInput w W) (sub : Subsolver n d)
    (pins : ∀ z ∈ D, sub (query W D z.1) (queryDom (pairs W D) D z.1 z.2) = true →
      Sat (query W D z.1) (queryDom (pairs W D) D z.1 z.2))
    (weak : ∀ z ∈ D, sub (every w D W) (pinAt D z) = true ↔ Sat (every w D W) (pinAt D z))
    (hit : regularTest sub w W D = true) : PolyLaws.Regular P W := by
  simp only [regularTest,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨cc,live⟩,tests⟩,connected⟩,all⟩ := hit
  have consistent := cyclePrune_consistent (listNetwork W) D
  rw [cc] at consistent
  refine ⟨hw,live,cl,consistent,passed_irreducible W D consistent.1 live
    (fun v a ha => pins (v,a) ha (tests (v,a) ha)),?_,free,(checkEvery_fixed w W D weak).mp all⟩
  intro v ov a b ha hb
  exact (outside_spec ha hb).mp (connected v ((PolyCheckTuple.active_iff ..).mpr ov) a b ha hb)

end ZhukCSP.PolyWeakening
