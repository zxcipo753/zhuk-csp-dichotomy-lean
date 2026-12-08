import ZhukCSP.Algorithm

namespace ZhukCSP.Algorithm

open Search

/-- Counts executed search nodes and cycle-filtering passes. A fork is a
node at which both recursive calls actually execute. -/
def Result.Bounded (r : Result) (fuel B : Nat) :=
  r.nodes ≤ fuel * 2^r.forkDepth ∧ r.passes ≤ r.nodes * B

theorem one_bounded {r : Result} {fuel cost B} (h : r.Bounded fuel B) (c : cost ≤ B) :
    (one cost r).Bounded (fuel+1) B := by
  have pos : 0 < 2^r.forkDepth := Nat.two_pow_pos _
  refine ⟨?_,?_⟩
  · change r.nodes+1 ≤ (fuel+1)*2^r.forkDepth
    rw [Nat.succ_mul]; exact Nat.add_le_add h.1 pos
  · change cost+r.passes ≤ (r.nodes+1)*B
    rw [Nat.succ_mul,Nat.add_comm cost]; exact Nat.add_le_add h.2 c

theorem two_bounded {l r : Result} {fuel cost B} (hl : l.Bounded fuel B) (hr : r.Bounded fuel B)
    (c : cost ≤ B) : (two cost l r).Bounded (fuel+1) B := by
  let M := max l.forkDepth r.forkDepth
  have a := hl.1.trans (Nat.mul_le_mul_left fuel (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left l.forkDepth r.forkDepth)))
  have b := hr.1.trans (Nat.mul_le_mul_left fuel (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right l.forkDepth r.forkDepth)))
  change l.nodes ≤ fuel*2^M at a
  change r.nodes ≤ fuel*2^M at b
  have pos : 0 < 2^M := Nat.two_pow_pos _
  constructor
  · change 1+l.nodes+r.nodes ≤ (fuel+1)*2^(1+M)
    rw [Nat.add_comm 1 M,pow_succ,← Nat.mul_assoc,Nat.succ_mul]
    omega
  · change cost+l.passes+r.passes ≤ (1+l.nodes+r.nodes)*B
    simp only [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add c hl.2) hr.2

def passLimit (q : Nat) := (q+1)*(q^2+3)

theorem passLimit_mono : Monotone passLimit := by
  intro a b h
  exact Nat.mul_le_mul (Nat.add_le_add_right h 1) (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 3)

theorem run_bounded (qs : Input n d) (catalog : Catalog n d) (charts) (guard : Guard n d)
    (fuel) (D : State n d) : (run qs catalog charts guard fuel D).Bounded fuel (passLimit D.card) := by
  induction fuel generalizing D with
  | zero => exact ⟨by simp [run],by simp [run]⟩
  | succ fuel ih =>
    let E := (cyclePrune (listNetwork qs) D).1
    let cost := (cyclePrune (listNetwork qs) D).2
    have pass : cost ≤ passLimit D.card := cyclePrune_pass_bound .. 
    have sub : E ⊆ D := FiniteDescent.subset (cyclePass _) (cyclePass_subset _) D
    change (advance cost E (prepare qs catalog charts E) guard (run qs catalog charts guard fuel)).Bounded _ _
    cases e : prepare qs catalog charts E with
    | done b =>
      refine ⟨by simp [advance],?_⟩
      simpa [advance] using pass
    | cut choice =>
      obtain ⟨c,hc⟩ := choice
      have branch (b) : (run qs catalog charts guard fuel (side E c b)).Bounded fuel (passLimit D.card) := by
        have h := ih (side E c b)
        have card := (side_card_lt E c hc b).le.trans (Finset.card_le_card sub)
        exact ⟨h.1,h.2.trans (Nat.mul_le_mul_left _ (passLimit_mono card))⟩
      simp only [advance]; split
      · exact one_bounded (branch true) pass
      · exact two_bounded (branch true) (branch false) pass

/-- With at most K genuine two-child decisions on any executed path, the
number of calls is at most (nd+1)2^K. Each call includes at most
(nd+1)((nd)^2+3) consistency passes. -/
theorem search_size_bound (qs : Input n d) (catalog : Catalog n d) (charts) (guard : Guard n d)
    (D : State n d) (K : Nat) :
    let r := run qs catalog charts guard (D.card+1) D
    r.forkDepth ≤ K → r.nodes ≤ (n*d+1)*2^K ∧ r.passes ≤ (n*d+1)*2^K*passLimit (n*d) := by
  intro r cap
  have h := run_bounded qs catalog charts guard (D.card+1) D
  have card : D.card ≤ n*d := by simpa using D.card_le_univ
  have nodes : r.nodes ≤ (n*d+1)*2^K := h.1.trans
    (Nat.mul_le_mul (Nat.add_le_add_right card 1) (Nat.pow_le_pow_right (by decide) cap))
  exact ⟨nodes,h.2.trans (Nat.mul_le_mul nodes (passLimit_mono card))⟩

end ZhukCSP.Algorithm
