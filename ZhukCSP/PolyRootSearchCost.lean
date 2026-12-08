import ZhukCSP.PolyMeasuredTables

namespace ZhukCSP.PolyMeter

open Search PolyComponents PolyCheckTuple PolyWeakening

/-- A flood pass tests pairs of surviving vertices against the scoped
tuples, then copies and compares the surviving lists. The seed scan
prices the same edge tests used in constructing cycle-consistency pairs. -/
def floodCharge (n rows d k : Nat) :=
  let N := n*d
  PolyCycleCost.seedCharge N rows k (d^k) + (N+1)^3*PolyCycleCost.word N rows k (d^k)

def flood (qs : Input n d) (D : State n d) (k : Nat) (root : Fin n × Fin d) :=
  FiniteDescent.run (fun X => (PolyComponents.step qs D X,floodCharge n qs.length d k))
    (fun _ => Finset.filter_subset ..) (D.erase root)

theorem flood_result (qs : Input n d) (D : State n d) (k root) :
    (flood qs D k root).1 = (outside qs D root).1 := by
  unfold flood outside; apply PolyCycleCost.same_states; intro _; rfl

theorem flood_bits (qs : Input n d) (D : State n d) (root) (arity : ArityBound k qs) :
    (flood qs D k root).2 ≤ (n*d+1)*(cycleRate d k*(n+qs.length+1)^14) := by
  let cost := floodCharge n qs.length d k
  have p : cost ≤ (PolyCycleCost.meteredPass qs k D).2 := by
    change _ + _ ≤ (_+_)+_; omega
  have first (f : State n d → State n d × Nat) (sub : ∀ X, (f X).1 ⊆ X) :
      (f D).2 ≤ (FiniteDescent.run f sub D).2 := by
    rw [FiniteDescent.run]; dsimp only; split <;> first | rfl | apply Nat.le_add_right
  have rate := p.trans ((first _ _).trans (cycle_cost qs D arity))
  have slots := (Finset.card_le_card (Finset.erase_subset root D)).trans (domain_slots D)
  apply (FiniteDescent.cost_le _ _ _ cost (fun _ _ => Nat.le_refl _)).trans
  exact Nat.mul_le_mul (Nat.add_le_add_right slots 1) rate

def timedFind (f : A → Bool × Nat) : List A → Option A × Nat
  | [] => (none,0)
  | x :: xs =>
    let v := f x
    if v.1 then (some x,v.2) else
      let rest := timedFind f xs
      (rest.1,v.2+rest.2)

theorem timedFind_result (f : A → Bool × Nat) (xs : List A) :
    (timedFind f xs).1 = xs.find? (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [timedFind,List.find?_cons]; cases (f x).1 <;> first | rfl | exact ih

theorem timedFind_bits (f : A → Bool × Nat) (xs : List A) (bound : ∀ a ∈ xs, (f a).2 ≤ b) :
    (timedFind f xs).2 ≤ xs.length*b := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h := bound x (by simp)
    have tail := ih (fun z hz => bound z (List.mem_cons_of_mem x hz))
    simp only [timedFind,List.length_cons,Nat.succ_mul]; split <;> dsimp only <;> omega

def floodTest (qs : Input n d) (D : State n d) (k) (u : Fin n) (a : Fin d) :=
  if (u,a) ∈ D then
    let out := flood qs D k (u,a)
    (decide ((∃ b, (u,b) ∈ D ∧ (u,b) ∈ out.1) ∧
      ∀ v, active qs v = true → ∃ b, (v,b) ∈ D ∧ (v,b) ∉ out.1),out.2)
  else (false,0)

def rootTest (qs : Input n d) (D : State n d) (k) (u : Fin n) :=
  if active qs u then
    let tested := timedFind (floodTest qs D k u) (List.finRange d)
    (tested.1.isSome,tested.2)
  else (false,0)

theorem rootTest_result (qs : Input n d) (D : State n d) (k u) :
    (rootTest qs D k u).1 = PolyNonlinked.canSplit qs D u := by
  unfold rootTest PolyNonlinked.canSplit
  cases active qs u with
  | false => rfl
  | true =>
    simp only [ite_true,Bool.true_and,timedFind_result]
    apply Bool.eq_iff_iff.mpr
    rw [List.find?_isSome,decide_eq_true_iff]
    apply exists_congr; intro a
    simp only [List.mem_finRange,true_and,floodTest,flood_result]
    split <;> simp_all

def rootSearch (qs : Input n d) (D : State n d) (k) := timedFind (rootTest qs D k) (List.finRange n)

theorem rootSearch_result (qs : Input n d) (D : State n d) (k) :
    (rootSearch qs D k).1 = (List.finRange n).find? (PolyNonlinked.canSplit qs D) := by
  simp only [rootSearch,timedFind_result,rootTest_result]

def floodRate (d k : Nat) := d*(d+1)*cycleRate d k

theorem rootSearch_bits (qs : Input n d) (D : State n d) (arity : ArityBound k qs) :
    (rootSearch qs D k).2 ≤ floodRate d k*(n+qs.length+1)^16 := by
  let S := n+qs.length+1
  let p := (n*d+1)*(cycleRate d k*S^14)
  have one (u : Fin n) (a : Fin d) : (floodTest qs D k u a).2 ≤ p := by
    unfold floodTest; split <;> first | exact Nat.zero_le _ | exact flood_bits qs D (u,a) arity
  have test (u : Fin n) : (rootTest qs D k u).2 ≤ d*p := by
    unfold rootTest; split
    · simpa only [List.length_finRange] using timedFind_bits (floodTest qs D k u) (List.finRange d) (fun a _ => one u a)
    · exact Nat.zero_le _
  have nf : n ≤ S := by dsimp [S]; omega
  have nd : n*d+1 ≤ (d+1)*S := by
    have x := Nat.mul_le_mul_right d nf
    rw [Nat.succ_mul,Nat.mul_comm d]; dsimp [S] at *; omega
  have actual := timedFind_bits (rootTest qs D k) (List.finRange n) (fun u _ => test u)
  rw [List.length_finRange] at actual
  exact actual.trans ((Nat.mul_le_mul nf (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _ nd))).trans_eq
    (by dsimp only [floodRate,S]; ring))

end ZhukCSP.PolyMeter
