import ZhukCSP.PolyExecutionProfile

namespace ZhukCSP.PolyMeter

open Search PolyWeakening Program

theorem localCalls_bound (B : Nat) : localCalls B ≤ 32*(B+1)^7 := by
  unfold localCalls domainCalls roundCalls separatedCalls
  ring_nf
  omega

def branching (d k : Nat) := 32*(scale d k + 1)^7

theorem frame_calls (n rows d k : Nat) :
    localCalls (frameSize n rows d k) ≤ branching d k*(n+rows+1)^7 := by
  apply (localCalls_bound _).trans
  have h : frameSize n rows d k + 1 ≤ (scale d k+1)*(n+rows+1) := by
    unfold frameSize; rw [Nat.succ_mul]; omega
  exact (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h 7)).trans_eq (by simp [branching,mul_pow,Nat.mul_assoc])

def expansion (d k : Nat) := (scopeTables d k)^2 + 1

theorem child_size {q : Query n d} (ok : allowed n d k m q) :
    n+q.1.length+1 ≤ expansion d k*(n+m+1) := by
  have h := ok.2
  dsimp only [childCapacity] at h
  unfold expansion
  rw [Nat.succ_mul]
  have extra := Nat.mul_le_mul_right ((scopeTables d k)^2) (show m ≤ n+m+1 by omega)
  rw [Nat.mul_comm (n+m+1)] at extra
  rw [Nat.mul_assoc,← pow_two] at h
  omega

/-- At depth h the size of each child grows by a template constant.
Its exponent remains the exponent of the previous level. -/
def coefficient (d k localBits degree : Nat) : Nat → Nat
  | 0 => localBits
  | h+1 => localBits + branching d k * coefficient d k localBits degree h * (expansion d k)^(degree+7*h)

theorem execution_polynomial (next : Input n d → State n d → NetworkProgram n d (PolySolve.DecisionStep n d))
    (frame : Input n d → State n d → Nat) (L a : Nat)
    (base : ∀ qs D, ArityBound k qs → frame qs D ≤ L*(n+qs.length+1)^a)
    (localWork : ∀ qs D, ArityBound k qs → ∃ b,
      Fits (allowed n d k qs.length) b (localCalls (frameSize n qs.length d k)) (passes (next qs) (D.card+1) D) ∧
      frame qs D+b ≤ L*(n+qs.length+1)^a)
    (h : Nat) (q : Query n d) (arity : ArityBound k q.1) :
    (execute next frame h q).2 ≤ coefficient d k L a h*(n+q.1.length+1)^(a+7*h) := by
  induction h generalizing q with
  | zero => simpa only [execute,coefficient,Nat.mul_zero,Nat.add_zero] using base q.1 q.2 arity
  | succ h ih =>
    obtain ⟨qs,D⟩ := q
    let S := n+qs.length+1
    let e := a+7*h
    let C := coefficient d k L a h
    let G := expansion d k
    let Q := branching d k
    have positive : 1 ≤ S := Nat.zero_lt_succ _
    have grow : S^a ≤ S^(a+7*(h+1)) := Nat.pow_le_pow_right positive (by omega)
    have loc := base qs D arity
    simp only [execute]
    split
    · exact Nat.mul_le_mul (Nat.le_add_right L _) grow |>.trans' loc
    obtain ⟨b,fit,small⟩ := localWork qs D arity
    have price (r : Query n d) (ok : allowed n d k qs.length r) :
        (execute next frame h r).2 ≤ C*(G*S)^e := by
      exact (ih r ok.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (child_size ok) _))
    have cost := fit.run_bound (execute next frame h) price
    have calls := Nat.mul_le_mul_right (C*(G*S)^e) (frame_calls n qs.length d k)
    calc
      _ ≤ frame qs D + (b+localCalls (frameSize n qs.length d k)*(C*(G*S)^e)) := Nat.add_le_add_left cost _
      _ ≤ L*S^a+(Q*S^7)*(C*(G*S)^e) := by dsimp only [S,Q] at *; omega
      _ ≤ L*S^(a+7*(h+1))+(Q*S^7)*(C*(G*S)^e) := Nat.add_le_add_right (Nat.mul_le_mul_left _ grow) _
      _ = _ := by
        change _ = (L+Q*C*G^e)*S^(a+7*(h+1))
        rw [show a+7*(h+1) = e+7 by dsimp [e]; omega,pow_add,mul_pow]
        ring

end ZhukCSP.PolyMeter
