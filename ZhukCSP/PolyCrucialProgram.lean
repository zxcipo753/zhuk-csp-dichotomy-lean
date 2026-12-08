import ZhukCSP.PolyNetworkPrograms

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyIrreducibility PolyWeakening PolyMixed
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def missingPoint (P : Parameters w D) (qs : Input n d) :=
  findMissing (fun x => request (qs,P.pin x)) (probes P.p P.dim)

theorem missingPoint_value (o : Query n d → Bool) (P : Parameters w D) (qs : Input n d) :
    value o (missingPoint P qs) = firstMiss (P.test (Function.curry o) qs) := missing_value ..

theorem missingPoint_fits {ok : Query n d → Prop} (P : Parameters w D) (qs : Input n d)
    (allowed : ∀ x, ok (qs,P.pin x)) : Fits ok 0 (1+P.totalDim) (missingPoint P qs) := by
  simpa only [missingPoint,probe_count,Nat.mul_one,Parameters.totalDim] using
    missing_fits (fun x => request (qs,P.pin x)) (probes P.p P.dim) (fun x _ => request_fits _ (allowed x))

def eraseOne (P : Parameters w D) {qs : Input n d} (M : Finset (Clause qs)) :
    NetworkProgram n d (Finset (Clause qs)) := do
  let cs ← domainFilter M (fun c => do
    if minimal M c then return (← missingPoint P (network (M.erase c))).isSome else return false)
  match (ordered cs).head? with
  | some c => return M.erase c
  | none => return M

theorem eraseOne_value (o : Query n d → Bool) (P : Parameters w D) {qs : Input n d} (M : Finset (Clause qs)) :
    value o (eraseOne P M) = (drop (coversAll P (Function.curry o)) M).1 := by
  simp only [eraseOne,value_bind,domainFilter_value]
  have e : M.filter (fun a => value o (if minimal M a then do return (← missingPoint P (network (M.erase a))).isSome else pure false)) =
      removable (coversAll P (Function.curry o)) M := by
    apply Finset.filter_congr; intro c _
    cases minimal M c <;> simp [coversAll,missingPoint_value]
  rw [e]; unfold drop; dsimp only
  cases (ordered (removable (coversAll P (Function.curry o)) M)).head? <;> rfl

theorem eraseOne_fits {ok : Query n d → Prop} (P : Parameters w D) {qs : Input n d} (M : Finset (Clause qs))
    (legal : ∀ N ⊆ M, ∀ x, ok (network N,P.pin x)) :
    Fits ok 0 (M.card*(1+P.totalDim)) (eraseOne P M) := by
  unfold eraseOne; apply Fits.bind (b := 0) (b' := 0) (q' := 0)
  · apply domainFilter_fits; intro c _; split
    · exact (missingPoint_fits P _ (legal _ (Finset.erase_subset ..))).bind (b' := 0) (q' := 0) (fun _ => Fits.result _)
    · constructor
  · intro cs; split <;> constructor

/-- Iteration is bounded by the initial clause count. A proper deletion
uses exactly one new call to the critical-pool pass. -/
def prunePool (P : Parameters w D) {qs : Input n d} : Nat → Finset (Clause qs) → NetworkProgram n d (Finset (Clause qs))
  | 0, M => pure M
  | k+1, M => do
    let N ← eraseOne P M
    if N ⊂ M then prunePool P k N else return M

theorem prunePool_value (o : Query n d → Bool) (P : Parameters w D) {qs : Input n d}
    (fuel) (M : Finset (Clause qs)) (room : M.card < fuel) :
    value o (prunePool P fuel M) = (crucial (coversAll P (Function.curry o)) M).1 := by
  let full := coversAll P (Function.curry o) (qs := qs)
  induction fuel generalizing M with
  | zero => omega
  | succ k ih =>
    simp only [prunePool,value_bind,eraseOne_value]
    let N := (drop full M).1
    have le : N ⊆ M := drop_sub full M
    by_cases eqn : N = M
    · rw [ite_eq_right (show ¬ N ⊂ M by rw [eqn]; exact irrefl _)]
      change M = (FiniteDescent.run _ _ M).1
      rw [FiniteDescent.run,dite_eq_left eqn]
    · have lt := Finset.ssubset_iff_subset_ne.mpr ⟨le,eqn⟩
      rw [ite_eq_left (show N ⊂ M from lt)]
      change value o (prunePool P k N) = (FiniteDescent.run _ _ M).1
      rw [FiniteDescent.run,dite_eq_right eqn]
      exact ih N (by have := Finset.card_lt_card lt; omega)

theorem prunePool_fits {ok : Query n d → Prop} (P : Parameters w D) {qs : Input n d}
    (fuel) (M : Finset (Clause qs)) (cap : M.card ≤ size) (legal : ∀ N ⊆ M, ∀ x, ok (network N,P.pin x)) :
    Fits ok 0 (fuel*(size*(1+P.totalDim))) (prunePool P fuel M) := by
  induction fuel generalizing M with
  | zero => constructor
  | succ k ih =>
    simp only [prunePool,Nat.succ_mul,Nat.add_comm (k*_) (size*_)]
    apply ((eraseOne_fits P M legal).mono (by rfl) (Nat.mul_le_mul_right _ cap)).bind (b' := 0)
    intro N; split
    next lt => exact ih N ((Finset.card_le_card lt.subset).trans cap) (fun K h => legal K (h.trans lt.subset))
    next => constructor

end ZhukCSP.PolyMeter
