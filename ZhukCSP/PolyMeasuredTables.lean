import ZhukCSP.PolyPaidProgram

namespace ZhukCSP.PolyMeter

open Search PolySolve PolyWeakening PolyBitCost Gaussian

def cycle (qs : Input n d) (k : Nat) (D : State n d) :=
  FiniteDescent.run (PolyCycleCost.meteredPass qs k) (fun _ => Finset.filter_subset ..) D

theorem cycle_result (qs : Input n d) (k : Nat) (D : State n d) :
    (cycle qs k D).1 = (cyclePrune (listNetwork qs) D).1 := by
  apply PolyCycleCost.same_states
  intro X; simp only [PolyCycleCost.meteredPass,cyclePass,PolyCycleCost.pairs_agree]

def cycleRate (d k : Nat) := 384*(d+k+d^k+3)^14

theorem cycle_cost (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    (cycle qs k D).2 ≤ cycleRate d k*(n+qs.length+1)^14 := PolyCycleCost.fixed_cycle_polynomial qs k h D

def measuredChart (F : FieldChart (Fin n) (Fin d)) (qs : Input n d) (D : State n d) : Option Bool × Nat :=
  let _ := F.prime
  let tables := F.tables qs D
  if qs.all (fun q => decide (F.Saturated D q)) && tables.all F.affineTest then
    let rs := compileTables F.p tables
    let result := dense F.p n rs
    (some result.1,result.2)
  else (none,0)

theorem measuredChart_result (F : FieldChart (Fin n) (Fin d)) (qs : Input n d) (D : State n d) :
    (measuredChart F qs D).1 = F.attempt qs D := by
  let _ := F.prime
  unfold measuredChart FieldChart.attempt; dsimp only; split
  · apply congrArg some; apply Bool.eq_iff_iff.mpr
    exact (dense_bit_complexity ..).1.trans (solve_isSome_iff _).symm
  · rfl

def chartRate (p k : Nat) := 2048*(p+1)^2*(p^(max k 1+1)+1)^5

theorem measuredChart_cost (F : FieldChart (Fin n) (Fin d)) (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    (measuredChart F qs D).2 ≤ chartRate F.p k*(n+qs.length+1)^5 := by
  let _ := F.prime
  let ts := F.tables qs D
  have arity (q) (hq : q ∈ ts) : q.arity ≤ max k 1 := by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hq; exact (h r mem).trans (Nat.le_max_left ..)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq; exact Nat.le_max_right .. 
  let P := F.p^(max k 1+1)
  have size : (compileTables F.p ts).length ≤ (qs.length+n)*P := by
    suffices bound : ∀ (us : List (Table (Fin n) (ZMod F.p))), (∀ q ∈ us, q.arity ≤ max k 1) →
        (compileTables F.p us).length ≤ us.length*P by simpa [ts,FieldChart.tables] using bound ts arity
    intro us; induction us with
    | nil => simp [compileTables]
    | cons r us ih =>
      intro ar
      simp only [compileTables,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (us.length*P)]
      exact Nat.add_le_add ((tableEquations_bound ..).trans (Nat.pow_le_pow_right F.prime.out.pos
        (Nat.add_le_add_right (ar r (by simp)) 1))) (ih (fun q hq => ar q (List.mem_cons_of_mem _ hq)))
  unfold measuredChart; dsimp only; split
  · apply (dense_bit_complexity ..).2.trans
    have dim : n+(compileTables F.p ts).length+1 ≤ (P+1)*(n+qs.length+1) := by
      rw [Nat.succ_mul]
      have z := Nat.mul_le_mul_left P (show qs.length+n ≤ n+qs.length+1 by omega)
      rw [Nat.mul_comm (qs.length+n)] at size; omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 5)).trans_eq (by simp [chartRate,P,mul_pow,Nat.mul_assoc])
  · exact Nat.zero_le _

def residueCheck (qs : Input n d) (D : State n d) : Option Bool × Nat :=
  if hp : d.Prime then measuredChart ⟨d,⟨hp⟩,fun _ a => a.val⟩ qs D else (none,0)

theorem residue_result (qs : Input n d) (D : State n d) :
    (residueCheck qs D).1 = Algorithm.tryCharts qs D (fieldCharts []) := by
  unfold residueCheck fieldCharts; split
  next hp =>
    simp only [List.nil_append,Algorithm.tryCharts,measuredChart_result]
    cases (FieldChart.attempt (⟨d,⟨hp⟩,fun _ a => a.val⟩ : FieldChart (Fin n) (Fin d)) qs D) <;> rfl
  next => rfl

theorem residue_cost (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    (residueCheck qs D).2 ≤ chartRate d k*(n+qs.length+1)^5 := by
  unfold residueCheck; split
  · exact measuredChart_cost _ _ _ h
  · exact Nat.zero_le _

end ZhukCSP.PolyMeter
