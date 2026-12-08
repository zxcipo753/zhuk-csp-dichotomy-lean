import ZhukCSP.PolyExecutionProfile

namespace ZhukCSP.PolyMeter

open Search PolySolve PolyWeakening

def signatureArity (S : Signature) := max 2 (Finset.univ.sup S.ar)

theorem compiled_arity (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rows : List I.Row) : ArityBound (signatureArity S) (compileInstance T rel I rows) := by
  intro q h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  cases I.atom i with
  | eq => exact Nat.le_max_left .. 
  | rel r _ => exact (Finset.le_sup (f := S.ar) (Finset.mem_univ r)).trans (Nat.le_max_right ..)

theorem arity_le (qs : Input n d) (bound : ArityBound k qs) : arityOf qs ≤ k := by
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih => exact max_le (bound q (by simp)) (ih (fun r h => bound r (List.mem_cons_of_mem q h)))

theorem height_mono (d : Nat) {a b : Nat} (le : a ≤ b) :
    PolyComplexity.relationHeight d a ≤ PolyComplexity.relationHeight d b := by
  unfold PolyComplexity.relationHeight rowBudget
  have pow := Nat.pow_le_pow_right (Nat.zero_lt_succ d) le
  gcongr

def depth (d k : Nat) := (d+1)*(PolyComplexity.relationHeight d k+1)

theorem fuel_le (qs : Input n d) (D : State n d) (h : ArityBound k qs) :
    recursionRank (arityOf qs) qs D+1 ≤ depth d k := by
  have dom : largest D ≤ d := Finset.sup_le fun v _ => by simpa using (fibre D v).card_le_univ
  let a := arityOf qs
  have ht : PolyComplexity.relationHeight d a ≤ PolyComplexity.relationHeight d k := height_mono d (arity_le qs h)
  have small := (maximum_le_height (arityOf_bound qs) D).trans ht
  have big := Nat.mul_le_mul dom (Nat.add_le_add_right ht 1)
  unfold recursionRank depth; rw [Nat.succ_mul]; dsimp [a] at big; omega

end ZhukCSP.PolyMeter
