import ZhukCSP.PrimLoops
import Mathlib.Logic.Function.Basic

namespace ZhukCSP.Stored

/-- Both branches and every leaf are fixed template data. Traversal reads a tag,
calls the test, branches on its Boolean result, and follows one child pointer. -/
inductive LookupTree (Q R : Type) where
  | value (x : R)
  | test (q : Q) (yes no : LookupTree Q R)

namespace LookupTree

def run (probe : Q → Prim Bool) : LookupTree Q R → Prim R
  | .value x => Prim.seq Prim.tag fun _ => Prim.ret x
  | .test q yes no => do
    let _ ← Prim.tag
    let b ← Prim.call fun _ => probe q
    Prim.branch b (fun _ => Prim.call fun _ => yes.run probe) (fun _ => Prim.call fun _ => no.run probe)

/-- Only preparation enumerates the two possible outcomes of a fixed local test. -/
def prepare [DecidableEq Q] : List Q → ((Q → Bool) → R) → LookupTree Q R
  | [], f => .value (f (fun _ => false))
  | q :: qs, f =>
    .test q (prepare qs (fun g => f (Function.update g q true)))
      (prepare qs (fun g => f (Function.update g q false)))

theorem run_prepare [DecidableEq Q] (qs : List Q) (f : (Q → Bool) → R) (probe : Q → Prim Bool) :
    ((prepare qs f).run probe).1 = f (fun q => if q ∈ qs then (probe q).1 else false) := by
  induction qs generalizing f with
  | nil => simp [prepare, run, Prim.seq, Prim.ret]
  | cons q qs ih =>
    change (Prim.branch (probe q).1 _ _).1 = _
    cases e : (probe q).1 with
    | false =>
      refine (ih (fun g => f (Function.update g q false))).trans (congrArg f (funext (fun z => ?_)))
      by_cases h : z = q <;> simp [Function.update, h, e]
    | true =>
      refine (ih (fun g => f (Function.update g q true))).trans (congrArg f (funext (fun z => ?_)))
      by_cases h : z = q <;> simp [Function.update, h, e]

theorem run_prepare_full [DecidableEq Q] (qs : List Q) (total : ∀ q, q ∈ qs)
    (f : (Q → Bool) → R) (probe : Q → Prim Bool) :
    ((prepare qs f).run probe).1 = f (fun q => (probe q).1) := by simp [run_prepare, total]

theorem run_prepare_cost [DecidableEq Q] (qs : List Q) (f : (Q → Bool) → R) (probe : Q → Prim Bool)
    (B : Nat) (hb : ∀ q, (probe q).2 ≤ B) :
    ((prepare qs f).run probe).2 ≤ 1+qs.length*(B+4) := by
  induction qs generalizing f with
  | nil => simp [prepare, run, Prim.seq, Prim.ret, Prim.tag]
  | cons q qs ih =>
    have cur := hb q
    change 1+((1+(probe q).steps)+(Prim.branch (probe q).1 _ _).steps) ≤ _
    rw [List.length_cons, Nat.succ_mul]
    cases (probe q).1 with
    | false =>
      have h := ih (fun g => f (Function.update g q false))
      change 1+((1+(probe q).steps)+(1+(1+((prepare qs (fun g => f (Function.update g q false))).run probe).steps))) ≤ _
      omega
    | true =>
      have h := ih (fun g => f (Function.update g q true))
      change 1+((1+(probe q).steps)+(1+(1+((prepare qs (fun g => f (Function.update g q true))).run probe).steps))) ≤ _
      omega

end LookupTree
end ZhukCSP.Stored
