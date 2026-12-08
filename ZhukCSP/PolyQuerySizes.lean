import ZhukCSP.PolyComponentProgram

namespace ZhukCSP.PolyMeter

open Search PolyIrreducibility PolyWeakening PolyLaws

/-- Number of distinct extensional tables obtainable on one old scope. -/
def scopeTables (d k : Nat) := 2 ^ rowBudget d k + 1

theorem alternatives_length {q : Table (Fin n) (Fin d)} (w : Op (Fin d) m) (D : State n d)
    (arity : q.arity ≤ k) : (alternatives w D q).length ≤ scopeTables d k := by
  simp only [alternatives,List.length_map,ordered,Finset.length_sort]
  apply (alternatives_bound ..).trans
  apply Nat.le_succ_of_le; apply Nat.pow_le_pow_right (by decide)
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ _) arity)

theorem every_length (qs : Input n d) (w : Op (Fin d) m) (D : State n d) (arity : ArityBound k qs) :
    (every w D qs).length ≤ qs.length * scopeTables d k := by
  induction qs with
  | nil => simp [every]
  | cons a qs ih =>
    simp only [every,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (alternatives_length w D (arity _ (by simp)))
      (ih (fun q h => arity q (List.mem_cons_of_mem _ h)))).trans_eq (Nat.add_comm ..)

theorem network_length {qs : Input n d} (M : Finset (Clause qs)) : (network M).length ≤ M.card := by
  simp only [network,List.length_map,frontier,ordered,Finset.length_sort]; exact Finset.card_filter_le .. 

def childCapacity (d k rows : Nat) := rows * scopeTables d k * scopeTables d k

def allowed (n d k rows : Nat) (q : Query n d) : Prop :=
  ArityBound k q.1 ∧ q.1.length ≤ childCapacity d k rows

theorem parent_allowed (qs : Input n d) (bound : ArityBound k qs) (E : State n d) :
    allowed n d k qs.length (qs,E) :=
  ⟨bound,(Nat.le_mul_of_pos_right qs.length (Nat.zero_lt_succ _)).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))⟩

theorem pool_allowed {qs : Input n d} (w : Op (Fin d) m) (D : State n d) (arity : ArityBound k qs)
    {M : Finset (Clause qs)} (sub : M ⊆ pool w D qs) (E : State n d) :
    allowed n d k qs.length (network M,E) :=
  ⟨frontier_arity arity M,((network_length M).trans ((Finset.card_le_card sub).trans
    (pool_bound w D qs arity))).trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))⟩

theorem domain_slots (D : State n d) : D.card ≤ n*d := by simpa using D.card_le_univ

end ZhukCSP.PolyMeter
