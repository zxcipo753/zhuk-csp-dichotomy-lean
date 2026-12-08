import ZhukCSP.PolyDomainProgram

namespace ZhukCSP.PolyMeter

open Search Program PolySolve PolyWeakening

def passes (next : State n d → NetworkProgram n d (DecisionStep n d)) : Nat → State n d → NetworkProgram n d Bool
  | 0,_ => pure false
  | j+1,D => do
    match ← next D with
    | .answer b => return b
    | .reduce E => passes next j E

theorem passes_value (o : Query n d → Bool) (next : State n d → NetworkProgram n d (DecisionStep n d))
    (h) (D) : value o (passes next h D) = reduceLoop (fun E => value o (next E)) h D := by
  induction h generalizing D with
  | zero => rfl
  | succ j ih => simp only [passes,value_bind,reduceLoop]; cases value o (next D) <;> first | rfl | apply ih

theorem passes_fits {ok : Query n d → Prop} (next : State n d → NetworkProgram n d (DecisionStep n d))
    (limit : ∀ D, Fits ok b q (next D)) (h) (D) : Fits ok (h*b) (h*q) (passes next h D) := by
  induction h generalizing D with
  | zero => constructor
  | succ j ih =>
    simp only [passes,Nat.succ_mul,Nat.add_comm (j*b) b,Nat.add_comm (j*q) q]
    apply (limit D).bind; intro s; cases s with
    | answer => constructor
    | reduce E => exact ih E

/-- Every demanded child runs the preceding level and returns its decision and charge. -/
def execute (next : Input n d → State n d → NetworkProgram n d (DecisionStep n d))
    (frame : Input n d → State n d → Nat) :
    Nat → Query n d → Bool × Nat
  | 0,(qs,D) => (qs.isEmpty && emptyInput D,frame qs D)
  | h+1,(qs,D) =>
    if qs.isEmpty then (emptyInput D,frame qs D) else
    let parent := passes (next qs) (D.card+1) D
    let result := run (execute next frame h) parent
    (result.1,frame qs D+result.2)

theorem execute_value {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (next : Input n d → State n d → NetworkProgram n d (DecisionStep n d))
    (agrees : ∀ o qs D, value o (next qs D) = domainRound C cert (Function.curry o) [] qs D)
    (frame) (h : Nat) (q : Query n d) :
    (execute next frame h q).1 = recurse C cert [] h q.1 q.2 := by
  induction h generalizing q with
  | zero => rfl
  | succ j ih =>
    obtain ⟨qs,D⟩ := q
    simp only [execute,recurse]; split
    · rfl
    simp only [run_value, passes_value,ih]
    exact congrArg (fun f => reduceLoop f (D.card+1) D) (funext (fun E => agrees _ qs E))

def localCalls (B : Nat) := (B+1)*domainCalls B

theorem level_fits {T : Template S (Fin d)} (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (qs : Input n d) (arity : ArityBound k qs) (D : State n d) :
    Fits (allowed n d k qs.length) 0 (localCalls (frameSize n qs.length d k))
      (passes (domain C cert qs) (D.card+1) D) := by
  exact (passes_fits _ (fun E => domain_fits C cert qs E arity) _ D).mono (by simp)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right ((domain_slots D).trans (frame_bounds n qs.length d k).1) 1))

end ZhukCSP.PolyMeter
