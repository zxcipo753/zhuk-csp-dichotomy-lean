import ZhukCSP.PolyDomainBudget

namespace ZhukCSP.PolyMeter

open Search Program PolyWeakening
variable {T : Template S (Fin d)}

/-- Construct the child arguments at the parent, before consuming the
answer. The incoming frame separately pays to read the materialized
domain and its scoped tuples. -/
def prepare (bits : Nat) : Program Q A → Program Q A
  | .result a => pure a
  | .spend b next => .spend b fun u => prepare bits (next u)
  | .ask q next => .spend bits fun _ => .ask q fun b => prepare bits (next b)

theorem prepare_value (bits : Nat) (o : Q → Bool) (p : Program Q A) : value o (prepare bits p) = value o p := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact ih (o q)

theorem prepare_fits {ok : Q → Prop} {p : Program Q A} (h : Fits ok b c p) (price) :
    Fits ok (b+c*price) c (prepare price p) := by
  induction h with
  | result => constructor
  | spend _ lim ih => exact Fits.spend ih (by omega)
  | @ask bits calls total q f legal tail lim ih =>
    have room := Nat.mul_le_mul_right price lim
    rw [Nat.succ_mul] at room
    exact Fits.spend (Fits.ask legal ih lim) (by omega)

/-- Argument preparation reads the current affine coordinates, projects
or pins the domains and supports a component flood for a masked root.
This price is incurred for each requested child. -/
def queryPrice (C : PolyPreprocess.Catalog d) (k n m : Nat) :=
  let width := extent C k n m
  Kernel.probes.schedule.bits width + Kernel.graph.schedule.bits width

def queryRate (C : PolyPreprocess.Catalog d) (k : Nat) := (2*Kernel.weight)*(tableScale C k)^13

theorem query_bits (C : PolyPreprocess.Catalog d) (k n m) :
    queryPrice C k n m ≤ queryRate C k*(n+m+1)^13 := by
  let W := extent C k n m
  have pos := extent_pos C k n m
  have op (a : Kernel) (degree : a.schedule.degree ≤ 13) : a.schedule.bits W ≤ Kernel.weight*W^13 :=
    (a.schedule.polynomial pos).trans (Nat.mul_le_mul (Kernel.all_degrees a).2 (Nat.pow_le_pow_right pos degree))
  exact (Nat.add_le_add (op .probes (by decide)) (op .graph (by decide))).trans_eq
    (by dsimp only [W,extent,queryRate]; ring)

def preparedDomain (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k : Nat) (qs : Input n d) (D : State n d) :=
  prepare (queryPrice C k n qs.length) (paidDomain C cert k qs D)

theorem prepared_value (o : Query n d → Bool) (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k qs D) :
    value o (preparedDomain C cert k qs D) = PolySolve.domainRound C cert (Function.curry o) [] qs D := by
  rw [preparedDomain,prepare_value,paidDomain_value]

end ZhukCSP.PolyMeter
