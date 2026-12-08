import ZhukCSP.PolyWeakeningRank
import ZhukCSP.PolyBitCost

namespace ZhukCSP.PolyComplexity

/-- Rank envelope for a coherent table, including arity zero. -/
def relationHeight (d k : Nat) :=
  (k*(k*d+1)+k*d)*(PolyWeakening.rowBudget d k+1) + PolyWeakening.rowBudget d k

theorem rank_bound {h k : Nat} (U : Finset (Tuple (Fin d) h)) (hk : h ≤ k) :
    PolyWeakening.rank d k U ≤ relationHeight d k := by
  unfold PolyWeakening.rank relationHeight
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hk)
    ((PolyWeakening.mass_bound U).trans (Nat.mul_le_mul_right d hk)))) (Nat.sub_le _ _)

/-- Local work and the costs of actual children add, even when children
are queried for different pins or different weakenings. -/
inductive Execution where
  | frame (bits : Nat) (children : List Execution)

def Execution.cost : Execution → Nat
  | .frame b cs => b + (cs.map Execution.cost).sum

/-- Per-frame bounds, with a global size parameter after fixing a common
pool of scoped relations. The height counts nested calls, not iterations
of the single-branch domain loop. -/
inductive Limited (localBits queries : Nat) : Nat → Execution → Prop where
  | leaf {b} : b ≤ localBits → Limited localBits queries 0 (.frame b [])
  | frame {h b cs} : b ≤ localBits → cs.length ≤ queries →
      (∀ c ∈ cs, Limited localBits queries h c) → Limited localBits queries (h+1) (.frame b cs)

theorem sum_cost (cs : List Execution) (M : Nat) (bound : ∀ c ∈ cs, c.cost ≤ M) :
    (cs.map Execution.cost).sum ≤ cs.length * M := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (cs.length*M)]; exact Nat.add_le_add (bound _ (by simp))
      (ih (fun x h => bound _ (List.mem_cons_of_mem _ h)))

theorem cost_le {t : Execution} (lim : Limited b q h t) : t.cost ≤ b*(q+1)^h := by
  induction lim with
  | leaf hb => simpa [Execution.cost] using hb
  | @frame j v cs hv kids _ ih =>
    have total := (sum_cost cs _ ih).trans (Nat.mul_le_mul_right _ kids)
    rw [Execution.cost]
    calc
      _ ≤ b + q*(b*(q+1)^j) := Nat.add_le_add hv total
      _ ≤ b*(q+1)^(j+1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow j (q+1) (by omega)]

/-- Substitution of polynomial bounds into the call-tree estimate. Both
coefficients and the depth must be independent of the input size. -/
theorem fixed_depth_polynomial {t : Execution} (S : Nat) (pos : 0 < S)
    (lim : Limited (B*S^a) (Q*S^e) h t) :
    t.cost ≤ (B*(Q+1)^h)*S^(a+e*h) := by
  have one : 1 ≤ S^e := Nat.pow_pos pos
  have base : Q*S^e+1 ≤ (Q+1)*S^e := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ (B*S^a)*(Q*S^e+1)^h := cost_le lim
    _ ≤ (B*S^a)*((Q+1)*S^e)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)
    _ = _ := by rw [mul_pow,pow_add,pow_mul]; ring

end ZhukCSP.PolyComplexity
