import ZhukCSP.PolyOracleScans

namespace ZhukCSP.PolyMeter

open Gaussian PolyMixed Program

def findMissing (test : A → Program Q Bool) (xs : List A) : Program Q (Option A) :=
  scan (fun a => do if ← test a then return none else return some a) xs

theorem missing_value (o : Q → Bool) (test : A → Program Q Bool) (xs) :
    value o (findMissing test xs) = xs.find? (fun a => !(value o (test a))) := by
  simp only [findMissing,value_scan,value_bind]
  induction xs with
  | nil => rfl
  | cons a xs ih => cases eqn : value o (test a) <;> simp [eqn,ih,List.findSome?,List.find?]

theorem missing_fits {ok : Q → Prop} (test : A → Program Q Bool) (xs) (h : ∀ a ∈ xs, Fits ok 0 k (test a)) :
    Fits ok 0 (xs.length*k) (findMissing test xs) := by
  apply (fits_scan (b := 0) _ xs _).mono (by simp) (by rfl)
  intro a ha; simpa using (h a ha).bind (b' := 0) (q' := 0)
    (f := fun b => if b then pure none else pure (some a)) (fun b => by cases b <;> constructor)

/-- Read a finite batch of query answers and retain both its inputs and
outputs for a subsequent local computation. -/
def sample [DecidableEq A] (test : A → Program Q Bool) (xs : List A) : Program Q (A → Bool) := do
  let ys ← visit (fun x => do let b ← test x; return (x,b)) xs
  return fun x => (ys.lookup x).getD false

theorem sample_value [DecidableEq A] (o : Q → Bool) (test : A → Program Q Bool) (xs : List A) {a}
    (mem : a ∈ xs) : value o (sample test xs) a = value o (test a) := by
  simp only [sample,value_bind,value_pure,value_visit]
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : a = x
    · subst x; simp
    · simpa [List.lookup,show (a == x) = false from beq_eq_false_iff_ne.mpr same] using ih (List.mem_cons.mp mem |>.resolve_left same)

theorem sample_fits [DecidableEq A] {ok : Q → Prop} (test : A → Program Q Bool) (xs)
    (h : ∀ a ∈ xs, Fits ok 0 k (test a)) : Fits ok 0 (xs.length*k) (sample test xs) := by
  unfold sample
  apply (Fits.bind (b := 0) (q := xs.length*k) (b' := 0) (q' := 0) _ (fun _ => Fits.result _)).mono (by simp) (by simp)
  apply (fits_visit (b := 0) _ xs _).mono (by simp) (by rfl)
  intro a ha; exact (h a ha).bind (b' := 0) (q' := 0) (fun _ => Fits.result _)

variable {p N : Nat} [Fact p.Prime]

def axes (t : Tuple (ZMod p) N) :=
  (List.finRange N).flatMap fun i => (List.finRange p).map fun a => t + (a.val : ZMod p) • Pi.single i 1

theorem axes_mem (t : Tuple (ZMod p) N) (i : Fin N) (a : ZMod p) :
    t + a • Pi.single i 1 ∈ axes t := by
  refine List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨⟨a.val,a.val_lt⟩,List.mem_finRange _,?_⟩⟩
  simp

theorem axes_length (t : Tuple (ZMod p) N) : (axes t).length = N*p := by
  simp [axes,List.length_flatMap]

def equation (test : Tuple (ZMod p) N → Program Q Bool) (t : Tuple (ZMod p) N) : Program Q (Row (ZMod p) N) := do
  let read ← sample test (axes t)
  return recoverEquation p read t

theorem equation_value (o : Q → Bool) (test : Tuple (ZMod p) N → Program Q Bool) (t) :
    value o (equation test t) = recoverEquation p (fun x => value o (test x)) t := by
  simp only [equation,value_bind,value_pure]
  have eqn i : axisCoefficient p (value o (sample test (axes t))) t i =
      axisCoefficient p (fun x => value o (test x)) t i := by
    unfold axisCoefficient
    apply Finset.sum_congr rfl; intro a _; rw [sample_value o test _ (axes_mem t i a)]
  simp only [recoverEquation,funext eqn]

theorem equation_fits {ok : Q → Prop} (test : Tuple (ZMod p) N → Program Q Bool) (t)
    (h : ∀ a, Fits ok 0 k (test a)) : Fits ok 0 (N*p*k) (equation test t) := by
  unfold equation
  rw [← axes_length t]
  exact (sample_fits test (axes t) (fun a _ => h a)).bind
    (b' := 0) (q' := 0) (f := fun read => pure (recoverEquation p read t)) (fun _ => Fits.result _)

end ZhukCSP.PolyMeter
