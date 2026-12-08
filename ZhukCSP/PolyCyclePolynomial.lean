import ZhukCSP.PolyCycleBitCost

namespace ZhukCSP.PolyCycleCost

open Search

theorem word_bound {N m k r t : Nat} (hN : N+1 ≤ t) (hm : m+1 ≤ t) (hk : k+1 ≤ t) (hr : r+1 ≤ t) :
    word N m k r ≤ 64*t^3 := by
  unfold word
  have l := Nat.log2_le_self ((N+1)^2+(m+1)*(k+1)*(r+1)+1)
  have a := Nat.pow_le_pow_left hN 2
  have b := Nat.mul_le_mul (Nat.mul_le_mul hm hk) hr
  have one : 1 ≤ t := by omega
  have pow2 := Nat.pow_le_pow_right one (show 2 ≤ 3 by decide)
  have pow0 := Nat.one_le_pow 3 t one
  nlinarith only [l,a,b,pow2,pow0]

theorem envelope {N m k r t : Nat} (hn : N+1 ≤ t) (hm : m+1 ≤ t) (hk : k+1 ≤ t) (hr : r+1 ≤ t) :
    (N+1)*(seedCharge N m k r + (N^2+1)*pairCharge (N^2) N (word N m k r) + (N+1)^3*word N m k r) ≤ 384*t^14 := by
  have one : 1 ≤ t := by omega
  have c := word_bound hn hm hk hr
  have seed : seedCharge N m k r ≤ 64*t^13 := by
    unfold seedCharge
    calc
      _ ≤ t^2*t*t^4*t^2*t*(64*t^3) := by gcongr
      _ = _ := by ring
  have H : N^2+1 ≤ t^2 := (show N^2+1 ≤ (N+1)^2 by nlinarith).trans (Nat.pow_le_pow_left hn 2)
  have twice : 2*N^2+3 ≤ 3*t^2 := by omega
  have pair : pairCharge (N^2) N (word N m k r) ≤ 256*t^8 := by
    unfold pairCharge
    calc
      _ ≤ t^2*t*(3*t^2)*(64*t^3) + (t^2)^2*(64*t^3) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.pow_le_pow_right one (show 7 ≤ 8 by decide)]
  calc
    _ ≤ t*(64*t^13+t^2*(256*t^8)+t^3*(64*t^3)) := by gcongr
    _ ≤ 384*t^14 := by nlinarith only [Nat.pow_le_pow_right one (show 11 ≤ 14 by decide),
      Nat.pow_le_pow_right one (show 7 ≤ 14 by decide)]

/-- The degree covers scanning membership lists. All dependence on colour
count and maximum arity is in the constant B. -/
theorem fixed_cycle_polynomial (qs : Input n d) (k : Nat) (arity : ∀ q ∈ qs, q.arity ≤ k) (D : State n d) :
    let B := d + k + d^k + 3
    (metered qs k arity D).2 ≤ (384*B^14)*(n+qs.length+1)^14 := by
  intro B
  let S := n+qs.length+1
  have s : 1 ≤ S := Nat.zero_lt_succ _
  have b : 1 ≤ B := by dsimp [B]; omega
  have bigB : B ≤ B*S := Nat.le_mul_of_pos_right B s
  have bigS : S ≤ B*S := Nat.le_mul_of_pos_left S b
  have hn : n*d+1 ≤ B*S := calc
    _ ≤ (d+1)*(n+1) := by nlinarith
    _ ≤ B*S := Nat.mul_le_mul (by dsimp [B]; omega) (by dsimp [S]; omega)
  have h := envelope hn ((show qs.length+1 ≤ S by dsimp [S]; omega).trans bigS)
    ((show k+1 ≤ B by dsimp [B]; omega).trans bigB) ((show d^k+1 ≤ B by dsimp [B]; omega).trans bigB)
  apply (cycle_bits qs k arity D).trans
  simpa only [bound,mul_pow,Nat.mul_assoc,S] using h

end ZhukCSP.PolyCycleCost
