import ZhukCSP.PolyBitSchedule

namespace ZhukCSP.PolyMeter.Program

/-- Remove charges without changing the requests or their continuations. -/
def erase : Program Q A → Program Q A
  | .result a => pure a
  | .spend _ k => erase (k ())
  | .ask q k => .ask q fun b => erase (k b)

@[simp] theorem value_erase (o : Q → Bool) (p : Program Q A) : value o (erase p) = value o p := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact ih (o q)

@[simp] theorem erase_bind (p : Program Q A) (f : A → Program Q B) :
    erase (p >>= f) = (erase p >>= fun a => erase (f a)) := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask _ _ ih => apply congrArg (Program.ask _); exact funext ih

@[simp] theorem erase_pure (a : A) : erase (pure a : Program Q A) = pure a := rfl

theorem Fits.erase {ok : Q → Prop} {p : Program Q A} (h : Fits ok b c p) : Fits ok 0 c p.erase := by
  induction h with
  | result => constructor
  | spend _ _ ih => exact ih
  | ask good _ count ih => exact Fits.ask good ih count

/-- An instruction's rectangular schedule pays for its local work, while
the child calls made inside it retain their own traces. -/
def billed (bits : Nat) (f : Unit → Program Q A) : Program Q A := charge bits f

@[simp] theorem erase_billed (b : Nat) (f : Unit → Program Q A) : erase (billed b f) = (f ()).erase := rfl

inductive Within : Nat → Program Q A → Prop where
  | result (a : A) : Within b (.result a)
  | ask (q : Q) {f : Bool → Program Q A} (tail : ∀ a, Within b (f a)) : Within b (.ask q f)
  | spend {f : Unit → Program Q A} (tail : Within b (f ())) (limit : c+b ≤ t) : Within t (.spend c f)

theorem Within.mono {p : Program Q A} (h : Within b p) (le : b ≤ c) : Within c p := by
  induction h generalizing c with
  | result => constructor
  | ask _ _ ih => constructor; exact fun x => ih x le
  | spend _ lim ih => exact Within.spend (ih (by rfl)) (lim.trans le)

theorem Within.bind {p : Program Q A} {f : A → Program Q B} (h : Within b p)
    (tail : ∀ a, Within c (f a)) : Within (b+c) (p >>= f) := by
  induction h with
  | result a => exact (tail a).mono (Nat.le_add_left ..)
  | ask q _ ih => exact Within.ask q ih
  | spend _ lim ih => exact Within.spend ih (by omega)

theorem Fits.within {ok : Q → Prop} {p : Program Q A} (h : Fits ok b c p) : Within b p := by
  induction h with
  | result => constructor
  | spend _ bound ih => exact Within.spend ih bound
  | ask _ _ _ ih => exact Within.ask _ ih

theorem within_billed (f : Unit → Program Q A) {b : Nat} (h : b ≤ t) (prior : Within 0 (f ())) :
    Within t (billed b f) := Within.spend prior (by omega)

theorem Within.combine {ok : Q → Prop} {p : Program Q A} (bits : Within b p)
    (calls : Fits ok 0 c p.erase) : Fits ok b c p := by
  induction bits generalizing c with
  | result => constructor
  | ask q _ ih => cases calls with | ask good tail lim => exact Fits.ask good (fun x => ih x (tail x)) lim
  | spend _ lim ih => exact Fits.spend (ih calls) lim

end ZhukCSP.PolyMeter.Program
