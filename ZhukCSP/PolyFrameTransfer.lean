import ZhukCSP.PolyInputBitCost

namespace ZhukCSP.PolyMeter

open Search PolyWeakening

/-- Serial layout for a child call, with two words per domain entry, a
scope vector and one tagged vector per surviving tuple. The count uses
the table cardinalities supplied to this specific call. -/
def tableWords (q : Table (Fin n) (Fin d)) := (q.arity+2)*(q.rows.card+1)

def payloadWords (qs : Input n d) (D : State n d) :=
  2*(D.card+1)+(qs.map tableWords).sum+1

def copyBits (qs : Input n d) (D : State n d) (k : Nat) := payloadWords qs D * inputWord n qs.length d k

def copyRate (d k : Nat) :=
  (2*(d+1)+(k+2)*(rowBudget d k+1)+1)*(16*(d+k+2+(d+1)^k+3))

theorem copy_bound (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    copyBits qs D k ≤ copyRate d k*(n+qs.length+1)^2 := by
  let S := n+qs.length+1
  let t := (k+2)*(rowBudget d k+1)
  have tab (q : Table (Fin n) (Fin d)) (ar : q.arity ≤ k) : tableWords q ≤ t :=
    Nat.mul_le_mul (Nat.add_le_add_right ar 2) (Nat.add_le_add_right (row_bound _ ar) 1)
  have total (us : Input n d) (ar : ArityBound k us) : (us.map tableWords).sum ≤ us.length*t := by
    induction us with
    | nil => simp
    | cons q us ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (us.length*t)]
      exact Nat.add_le_add (tab q (ar q (by simp))) (ih (fun q m => ar q (List.mem_cons_of_mem _ m)))
  have size : 1 ≤ S := Nat.zero_lt_succ _
  have ds : D.card+1 ≤ (d+1)*S := by
    have x := domain_slots D
    have y := Nat.mul_le_mul_right d (show n ≤ S by dsimp [S]; omega)
    rw [Nat.succ_mul,Nat.mul_comm d]; omega
  have ts := (total qs h).trans (Nat.mul_le_mul_right t (show qs.length ≤ S by dsimp [S]; omega))
  have slots : payloadWords qs D ≤ (2*(d+1)+t+1)*S := by
    unfold payloadWords
    have dd := Nat.mul_le_mul_left 2 ds
    rw [← mul_assoc] at dd
    exact (Nat.add_le_add (Nat.add_le_add dd ts) size).trans_eq (by ring)
  have bits := input_word_bound n qs.length d k
  exact (Nat.mul_le_mul slots bits).trans_eq (by dsimp [copyRate,t,S]; ring)

end ZhukCSP.PolyMeter
