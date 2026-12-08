import ZhukCSP.PolyDomainScans

namespace ZhukCSP.PolyBitScans

open Search

private theorem sweep_bound (h : s ≤ W) (C e : Nat) :
    s*(C*(W+1)^e+3)+2 ≤ (C+5)*(W+1)^(e+1) := by
  let u := W+1
  have pos : 1 ≤ u^e := Nat.one_le_pow _ _ (by omega)
  have one : 1 ≤ u^(e+1) := Nat.one_le_pow _ _ (by omega)
  have cell : C*u^e+3 ≤ (C+3)*u^e := by rw [add_mul]; omega
  calc
    _ ≤ u*((C+3)*u^e)+2*u^(e+1) := Nat.add_le_add (Nat.mul_le_mul (by dsimp [u]; omega) cell) (by omega)
    _ = _ := by change _ = (C+5)*u^(e+1); rw [pow_succ]; ring

private theorem any_budget (s : Finset A) (h : s.card ≤ W) (f : A → Bool × Nat)
    (cap : ∀ a ∈ s, (f a).2 ≤ C*(W+1)^e) :
    (any s f).2 ≤ (C+5)*(W+1)^(e+1) := by
  apply (any_bits s f cap).trans
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by decide : 1 ≤ 2)).trans (sweep_bound h C e)

private theorem all_budget (s : Finset A) (h : s.card ≤ W) (f : A → Bool × Nat)
    (cap : ∀ a ∈ s, (f a).2 ≤ C*(W+1)^e) :
    (all s f).2 ≤ (C+5)*(W+1)^(e+1) := (all_bits s f cap).trans (sweep_bound h C e)

theorem index_budget (h : n ≤ W) (x y : Fin n) : (indexEq x y).2 ≤ 7*(W+1)^1 := by
  have le := indexEq_bits x y; have := Nat.log2_le_self n; simp only [pow_one]; omega

theorem pair_budget (hn : n ≤ W) (hd : d ≤ W) (v u : Fin n) (a b : Fin d) :
    (agrees v u a b).2 ≤ 15*(W+1)^1 := by
  have := index_budget hn v u; have := index_budget hd a b
  simp only [agrees]; split <;> simp only [pow_one] at * <;> omega

theorem member_budget (D : State n d) (cap : D.card ≤ W) (hn : n ≤ W) (hd : d ≤ W) (z) :
    (member D z).2 ≤ 20*(W+1)^2 := by
  apply any_budget (C := 15) (e := 1) _ cap
  intro t _; have := index_budget hn t.1 z.1; have := index_budget hd t.2 z.2
  dsimp only; split <;> simp only [pow_one] at * <;> omega

theorem same_budget (D E : State n d) (hD : D.card ≤ W) (hE : E.card ≤ W) (hn : n ≤ W) (hd : d ≤ W) :
    (sameDomain D E).2 ≤ 51*(W+1)^3 := by
  have a := all_budget D hD (member E) (fun z _ => member_budget E hE hn hd z)
  have b := all_budget E hE (member D) (fun z _ => member_budget D hD hn hd z)
  have pos : 1 ≤ (W+1)^3 := Nat.one_le_pow _ _ (Nat.zero_lt_succ W)
  change _ ≤ 25*(W+1)^3 at a b
  simp only [sameDomain]; split <;> dsimp only <;> omega

theorem tiny_budget (D : State n d) (hD : D.card ≤ W) (hn : n ≤ W) (hd : d ≤ W) :
    (tiny D).2 ≤ 25*(W+1)^3 :=
  all_budget D hD _ (fun _ _ => all_budget D hD _ (fun _ _ => pair_budget hn hd ..))

theorem row_budget (D : State n d) (q : Table (Fin n) (Fin d)) (hD : D.card ≤ W)
    (hn : n ≤ W) (hd : d ≤ W) (ha : q.arity ≤ W) (hr : q.rows.card ≤ W) :
    (rowTest D q).2 ≤ 56*(W+1)^4 := by
  apply any_budget (C := 51) (e := 3) _ hr; intro t _
  have ar : (Finset.univ : Finset (Fin q.arity)).card ≤ W := by simpa using ha
  have dom := all_budget _ ar (fun i => member D (q.scope i,t i)) (fun _ _ => member_budget _ hD hn hd _)
  have ps := all_budget _ ar (fun i => all Finset.univ fun j => agrees (q.scope i) (q.scope j) (t i) (t j))
    (fun i _ => all_budget _ ar _ (fun _ _ => pair_budget hn hd ..))
  have pos : 1 ≤ (W+1)^3 := Nat.one_le_pow _ _ (Nat.zero_lt_succ W)
  change _ ≤ 25*(W+1)^3 at dom ps
  dsimp only; split <;> dsimp only <;> omega

theorem rows_budget (D : State n d) (qs : Input n d) (hD : D.card ≤ W) (hn : n ≤ W) (hd : d ≤ W)
    (hs : ∀ q ∈ qs, q.arity ≤ W ∧ q.rows.card ≤ W) :
    (liveRows D qs).2 ≤ qs.length*(56*(W+1)^4+2)+1 := by
  induction qs with
  | nil => simp [liveRows]
  | cons q qs ih =>
    have tail := ih (fun s h => hs s (List.mem_cons_of_mem _ h))
    have cap := hs q (List.mem_cons_self ..)
    have row := row_budget D q hD hn hd cap.1 cap.2
    simp only [liveRows]; split <;> dsimp only <;> rw [List.length_cons,Nat.succ_mul] <;> omega

theorem live_budget (D : State n d) (qs : Input n d) (hD : D.card ≤ W) (hn : n ≤ W) (hd : d ≤ W)
    (hm : qs.length ≤ W) (hs : ∀ q ∈ qs, q.arity ≤ W ∧ q.rows.card ≤ W) :
    (live qs D).2 ≤ 79*(W+1)^5 := by
  have ncap : (Finset.univ : Finset (Fin n)).card ≤ W := by simpa using hn
  have ds := all_budget _ ncap (fun v => any D fun z => indexEq z.1 v)
    (fun _ _ => any_budget D hD _ (fun _ _ => index_budget hn ..))
  have bs := rows_budget D qs hD hn hd hs
  have sc := sweep_bound hm 56 4
  have more : (W+1)^3 ≤ (W+1)^5 := Nat.pow_le_pow_right (Nat.zero_lt_succ W) (by decide)
  have one : 1 ≤ (W+1)^5 := Nat.one_le_pow _ _ (Nat.zero_lt_succ W)
  have len := Nat.mul_le_mul_left qs.length (Nat.le_succ (56*(W+1)^4+2))
  change _ ≤ 17*(W+1)^3 at ds
  change _ ≤ 61*(W+1)^5 at sc
  change _ ≤ qs.length*(56*(W+1)^4+3) at len
  simp only [live]; split <;> dsimp only <;> omega

end ZhukCSP.PolyBitScans
