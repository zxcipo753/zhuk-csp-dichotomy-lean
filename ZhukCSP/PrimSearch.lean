import ZhukCSP.PrimLoops
import ZhukCSP.PrimVerifier

namespace ZhukCSP.Stored
open PolyExplicit

/-- Traverse assignments on concrete finite words. The algorithm also works on
obstructed templates. Its search tree can have one leaf per assignment. -/
def search (d : Nat) : (n : Nat) → (Vector (Fin d) n → Prim Bool) → Prim Bool :=
  Prim.down (ctx := fun n => Vector (Fin d) n → Prim Bool) (out := fun _ => Bool)
    (fun accept => Prim.seq (Prim.emptyVec _) (fun v => Prim.call fun _ => accept v))
    (fun _ accept prev => prev (fun v => Prim.someIndex d (fun x =>
      Prim.seq (Prim.push v x) (fun w => Prim.call fun _ => accept w))))

theorem search_spec (d n : Nat) (accept : Vector (Fin d) n → Prim Bool) :
    (search d n accept).1 = true ↔ ∃ v, (accept v).1 = true := by
  induction n with
  | zero =>
    change (accept #v[]).1 = true ↔ _
    exact ⟨fun h => ⟨_,h⟩, fun ⟨v,h⟩ => (show v = #v[] from Vector.ext (fun _ e => (Nat.not_lt_zero _ e).elim)) ▸ h⟩
  | succ n ih =>
    let ds (v : Vector (Fin d) n) := Prim.someIndex d (fun x =>
      Prim.seq (Prim.push v x) fun w => Prim.call fun _ => accept w)
    change (search d n ds).1 = true ↔ _
    rw [ih]
    simp only [ds, Prim.someIndex_spec]
    change (∃ (v : Vector (Fin d) n) (x : Fin d), (accept (v.push x)).1 = true) ↔ _
    exact ⟨fun ⟨v,x,h⟩ => ⟨_,h⟩, fun ⟨v,h⟩ => ⟨v.pop, v.back, by simpa using h⟩⟩

private theorem scan_accept_cost (p : Fin n → Prim Bool) (yes : ∀ i, (p i).1 = true)
    (B : Nat) (cost : ∀ i, B ≤ (p i).2) (j) (hj : j ≤ n) : j*B ≤ (Prim.allBelow p j hj).2 := by
  induction j with
  | zero => simp only [Nat.zero_mul,Nat.zero_le]
  | succ j ih =>
    have tail := ih (Nat.le_of_succ_le hj)
    have cell := cost ⟨j,hj⟩
    rw [Nat.succ_mul]
    change _ ≤ 1+(1+((1+(p ⟨j,hj⟩).steps)+(Prim.branch (p ⟨j,hj⟩).1 _ _).steps))
    rw [yes]
    change _ ≤ 1+(1+((1+(p ⟨j,hj⟩).steps)+(1+(1+(Prim.allBelow p j (Nat.le_of_succ_le hj)).steps))))
    omega

private theorem failed_any_cost (p : Fin n → Prim Bool) (no : ∀ i, (p i).1 = false)
    (B : Nat) (cost : ∀ i, B ≤ (p i).2) : n*B ≤ (Prim.someIndex n p).2 := by
  let f (i : Fin n) := Prim.seq (p i) Prim.negate
  have yes (i) : (f i).1 = true := by change !(p i).1 = true; rw [no]; rfl
  have bound (i) : B ≤ (f i).2 := (cost i).trans (Nat.le_add_right _ 1)
  exact (scan_accept_cost f yes B bound n (Nat.le_refl _)).trans (Nat.le_add_right _ 1)

/-- If every assignment is rejected, the counted search visits all leaves,
even when the verifier rejects some assignments on its first instruction. -/
theorem search_rejection_cost (d n : Nat) (accept : Vector (Fin d) n → Prim Bool)
    (no : ∀ s, (accept s).1 = false) : d^n ≤ (search d n accept).2 := by
  suffices lower : ∀ (k : Nat) (test : Vector (Fin d) k → Prim Bool) (B : Nat),
      (∀ s, (test s).1 = false) → (∀ s, B ≤ 1+(test s).2) → d^k*B ≤ (search d k test).2 by
    simpa only [Nat.mul_one] using lower n accept 1 no (fun _ => Nat.le_add_right 1 _)
  intro k
  induction k with
  | zero =>
    intro test B _ price
    rw [Nat.pow_zero,Nat.one_mul]
    have h := price #v[]
    change _ ≤ 1+(1+(1+(test #v[]).steps))
    omega
  | succ j ih =>
    intro test B fail price
    let testAt (v : Vector (Fin d) j) (a : Fin d) :=
      Prim.seq (Prim.push v a) fun z => Prim.call fun _ => test z
    let pass (v : Vector (Fin d) j) := Prim.someIndex d (testAt v)
    have rejected (v a) : (testAt v a).1 = false := fail (v.push a)
    have allFail (v) : (pass v).1 = false := Bool.eq_false_iff.mpr (fun h => by
      obtain ⟨a,ha⟩ := (Prim.someIndex_spec _).mp h
      exact Bool.noConfusion ((rejected v a).symm.trans ha))
    have costs (v) : d*B ≤ 1+(pass v).steps := by
      apply (failed_any_cost (testAt v) (rejected v) B (fun a => (price (v.push a)).trans
        (Nat.le_add_left ..))).trans
      exact Nat.le_add_left .. 
    have rest := ih pass (d*B) allFail costs
    rw [pow_succ,Nat.mul_assoc]
    change _ ≤ 1+(1+(1+(search d j pass).steps))
    omega

def Book.search {S : Signature} {symbols : Fin t ≃ S.Sym} (B : Book symbols d)
    (xs : Vector (Row symbols n) m) : Prim Bool := Stored.search d n (fun s => B.verify s xs)

theorem Book.search_spec {S : Signature} {symbols : Fin t ≃ S.Sym} (B : Book symbols d)
    {T : Template S (Fin d)} (ok : B.Exact T) (xs : Vector (Row symbols n) m) :
    (B.search xs).1 = true ↔ Solvable T (instanceOf xs) :=
  (Stored.search_spec ..).trans (B.certificate ok xs).symm

theorem Book.search_eq_decide {S : Signature} {symbols : Fin t ≃ S.Sym} (B : Book symbols d)
    {T : Template S (Fin d)} (ok : B.Exact T) (R : ∀ s, DecidablePred (T.rel s))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T) (xs : Vector (Row symbols n) m) :
    (B.search xs).1 = PolySolve.decide T R C valid (instanceOf xs) (List.finRange m) := by
  apply Bool.eq_iff_iff.mpr
  exact (B.search_spec ok xs).trans (PolySolve.decide_iff T R C valid (instanceOf xs) _
    (fun i => List.mem_finRange i)).symm

end ZhukCSP.Stored
