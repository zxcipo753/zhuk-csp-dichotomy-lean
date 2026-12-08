import ZhukCSP.PolyTotalRecursion

namespace ZhukCSP.PolyMeter

open Search

/-- A table-decision request and its current domains. -/
abbrev Query (n d : Nat) := Input n d × State n d

/-- A binary oracle program. Continuations are evaluated only along the
returned branch. Local bit work and recursive queries have separate prices. -/
inductive Program (Q A : Type) where
  | result (a : A)
  | spend (bits : Nat) (next : Unit → Program Q A)
  | ask (q : Q) (next : Bool → Program Q A)

namespace Program

def bind (m : Program Q A) (f : A → Program Q B) : Program Q B := match m with
  | .result a => f a
  | .spend b k => .spend b (fun u => (k u).bind f)
  | .ask q k => .ask q (fun b => (k b).bind f)

instance : Monad (Program Q) where
  pure := .result
  bind := bind

def value (oracle : Q → Bool) : Program Q A → A
  | .result a => a
  | .spend _ k => value oracle (k ())
  | .ask q k => value oracle (k (oracle q))

def run (oracle : Q → Bool × Nat) : Program Q A → A × Nat
  | .result a => (a,0)
  | .spend b k => let tail := run oracle (k ()); (tail.1,b+tail.2)
  | .ask q k => let child := oracle q
                 let tail := run oracle (k child.1)
                 (tail.1,child.2+tail.2)

theorem run_value (oracle : Q → Bool × Nat) (c : Program Q A) :
    (run oracle c).1 = value (fun q => (oracle q).1) c := by
  induction c with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact ih (oracle q).1

@[simp] theorem value_bind (o : Q → Bool) (c : Program Q A) (f : A → Program Q B) :
    value o (c >>= f) = value o (f (value o c)) := by
  induction c with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact ih (o q)

@[simp] theorem value_pure (o : Q → Bool) (a : A) :
    value o (pure a) = a := rfl

def request (q : Q) : Program Q Bool := .ask q .result

@[simp] theorem value_request (o : Q → Bool) (q : Q) : value o (request q) = o q := rfl

/-- Separate allowances for bit instructions and recursive calls. Every
oracle demand must satisfy the size bound on child instances. -/
inductive Fits (allowed : Q → Prop) : Nat → Nat → Program Q A → Prop where
  | result {bits calls : Nat} (a : A) : Fits allowed bits calls (.result a)
  | spend {bits calls total b : Nat} {k : Unit → Program Q A} : Fits allowed bits calls (k ()) → b+bits ≤ total →
      Fits allowed total calls (.spend b k)
  | ask {bits calls total : Nat} {q : Q} {k : Bool → Program Q A} : allowed q → (∀ b, Fits allowed bits calls (k b)) → calls+1 ≤ total →
      Fits allowed bits total (.ask q k)

theorem Fits.mono {ok : Q → Prop} {m : Program Q A} (h : Fits ok b hq m)
    (le : b ≤ B) (less : hq ≤ K) : Fits ok B K m := by
  induction h generalizing B K with
  | result => constructor
  | spend _ enough ih =>
    apply Fits.spend (ih (by rfl) less) (enough.trans le)
  | ask good _ enough ih =>
    apply Fits.ask good (fun b => ih b le (by rfl)) (enough.trans less)

theorem Fits.bind {ok : Q → Prop} {c : Program Q A} {f : A → Program Q B}
    (h : Fits ok b q c) (more : ∀ a, Fits ok b' q' (f a)) :
    Fits ok (b+b') (q+q') (c >>= f) := by
  induction h with
  | result a => exact (more a).mono (by omega) (by omega)
  | spend _ le ih => exact Fits.spend ih (by omega)
  | ask good _ le ih => exact Fits.ask good ih (by omega)

theorem Fits.run_bound {ok : Q → Prop} {c : Program Q A} (h : Fits ok b q c)
    (oracle : Q → Bool × Nat) (price : ∀ a, ok a → (oracle a).2 ≤ u) :
    (run oracle c).2 ≤ b+q*u := by
  induction h with
  | result => exact Nat.zero_le _
  | spend root le ih => dsimp only [run]; omega
  | @ask bits calls total req cont legal _ lim ih =>
    change (oracle req).2 + _ ≤ _
    have child := price req legal
    have tail := ih (oracle req).1
    have prod := Nat.mul_le_mul_right u lim
    rw [Nat.succ_mul] at prod; omega

end Program
end ZhukCSP.PolyMeter
