import ZhukCSP.PolyPaidLinear

namespace ZhukCSP.PolyMeter.Program

/-- Interpret abstract queries by executing a routine that constructs each
concrete request and returns its work. Only visited requests run the routine. -/
def translate (f : Q → R × Nat) : Program Q A → Program R A
  | .result a => pure a
  | .spend b k => charge b fun _ => translate f (k ())
  | .ask q k =>
    let pair := f q
    charge pair.2 fun _ => .ask pair.1 fun b => translate f (k b)

def rename (f : Q → R) : Program Q A → Program R A
  | .result a => pure a
  | .spend _ k => rename f (k ())
  | .ask q k => .ask (f q) fun b => rename f (k b)

theorem translate_erase (f : Q → R × Nat) (p : Program Q A) :
    (translate f p).erase = rename (fun q => (f q).1) p := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact congrArg (Program.ask (f q).1) (funext ih)

theorem translate_within (p : Program Q A) (h : Fits (fun _ => True) b k p)
    (f : Q → R × Nat) (bound : ∀ q, (f q).2 ≤ cap) : Within (b+k*cap) (translate f p) := by
  induction h with
  | result => constructor
  | spend prior lim ih => exact Within.spend ih (by omega)
  | @ask b k total q cont good tail calls ih =>
    have num := Nat.mul_le_mul_right cap calls
    rw [Nat.succ_mul] at num
    exact Within.spend (Within.ask _ ih) (by have := bound q; omega)

theorem rename_bind (f : Q → R) (p : Program Q A) (g : A → Program Q B) :
    rename f (p >>= g) = (rename f p >>= fun a => rename f (g a)) := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact congrArg (Program.ask (f q)) (funext ih)

theorem rename_visit (f : Q → R) (g : A → Program Q B) (xs : List A) :
    rename f (visit g xs) = visit (fun a => rename f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [visit,rename_bind,ih]; rfl

theorem rename_scan (f : Q → R) (g : A → Program Q (Option B)) (xs : List A) :
    rename f (scan g xs) = scan (fun a => rename f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scan,rename_bind]; congr 1; funext opt; cases opt <;> first | rfl | exact ih

theorem rename_sample [DecidableEq A] (f : Q → R) (g : A → Program Q Bool) (xs : List A) :
    rename f (sample g xs) = sample (fun a => rename f (g a)) xs := by
  simp only [sample,rename_bind,rename_visit]; rfl

theorem rename_missing (f : Q → R) (g : A → Program Q Bool) (xs : List A) :
    rename f (findMissing g xs) = findMissing (fun a => rename f (g a)) xs := by
  simp only [findMissing,rename_scan,rename_bind]; congr 1; funext a
  congr 1; funext b; cases b <;> rfl

theorem rename_equation {p : Nat} [Fact p.Prime] (f : Q → R) (g : Tuple (ZMod p) N → Program Q Bool) (t) :
    rename f (equation g t) = equation (fun a => rename f (g a)) t := by
  simp only [equation,rename_bind,rename_sample]; rfl

theorem rename_recover {prime dim : Fin k → Nat} [∀ i, Fact (prime i).Prime] (f : Q → R)
    (g : PolyMixed.Space prime dim → Program Q Bool) (t) :
    rename f (recover g t) = recover (fun a => rename f (g a)) t := by
  simp only [recover,rename_scan,rename_bind,rename_equation]; congr 1; funext i
  congr 1; funext row; split <;> rfl

theorem erase_eq_rename (p : Program Q A) : p.erase = rename id p := by
  induction p with
  | result => rfl
  | spend _ _ ih => exact ih ()
  | ask q _ ih => exact congrArg (Program.ask q) (funext ih)

end ZhukCSP.PolyMeter.Program
