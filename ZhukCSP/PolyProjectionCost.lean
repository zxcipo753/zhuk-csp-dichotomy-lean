import ZhukCSP.PolyMeasuredTables

namespace ZhukCSP.PolyMeter

open Search PolyProjection PolyIrreducibility PolyWeakening Program

/-- Build the pair matrix once for the whole projection pass. Each pin
uses that matrix for both its projected scopes and its domain box. -/
def pairMatrix (qs : Input n d) (k : Nat) (D : State n d) :=
  let w := PolyCycleCost.word (n*d) qs.length k (d^k)
  let r := PolyCycleCost.meteredPairs (pairSeed (listNetwork qs) D) w
  (r.1,PolyCycleCost.seedCharge (n*d) qs.length k (d^k)+r.2)

theorem matrix_agrees (qs : Input n d) (k : Nat) (D : State n d) :
    (pairMatrix qs k D).1 = pairs qs D := PolyCycleCost.pairs_agree .. 

theorem matrix_cost (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    (pairMatrix qs k D).2 ≤ cycleRate d k*(n+qs.length+1)^14 := by
  have pass : (pairMatrix qs k D).2 ≤ (PolyCycleCost.meteredPass qs k D).2 := Nat.le_add_right .. 
  have first (f : State n d → State n d × Nat) (sub : ∀ X, (f X).1 ⊆ X) :
      (f D).2 ≤ (FiniteDescent.run f sub D).2 := by
    rw [FiniteDescent.run]; dsimp only; split <;> first | rfl | apply Nat.le_add_right
  exact pass.trans ((first _ _).trans (cycle_cost qs D h))

def projectionWith (qs : Input n d) (D : State n d) (R : PairState (Fin n) (Fin d)) :=
  domainFilter D fun z =>
    request (qs.map (fun q => project q D (keep R D z.1)),queryDom R D z.1 z.2)

def measuredProjection (qs : Input n d) (k width : Nat) (D : State n d) :=
  let pair := pairMatrix qs k D
  billed (pair.2+Kernel.projection.schedule.bits width) (fun _ => projectionWith qs D pair.1)

theorem projection_erase (qs : Input n d) (k width) (D : State n d) :
    (measuredProjection qs k width D).erase = (projected qs D).erase := by
  simp only [measuredProjection,erase_billed,matrix_agrees]; rfl

end ZhukCSP.PolyMeter
