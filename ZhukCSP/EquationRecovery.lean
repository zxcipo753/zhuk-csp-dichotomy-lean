import ZhukCSP.AffineCSP
import ZhukCSP.LinearLifting

namespace ZhukCSP.Gaussian

/-- Probe every displacement on the ith coordinate axis through a known
excluded point. On a proper affine hyperplane at most one displacement hits. -/
def axisCoefficient (p : Nat) [Fact p.Prime] (test : Tuple (ZMod p) n → Bool)
    (t : Tuple (ZMod p) n) (i : Fin n) : ZMod p :=
  ∑ a : ZMod p, if test (t + a • Pi.single i 1) then a⁻¹ else 0

theorem axisCoefficient_eq (p : Nat) [Fact p.Prime] (test : Tuple (ZMod p) n → Bool)
    (f : Module.Dual (ZMod p) (Tuple (ZMod p) n)) (c : ZMod p)
    (spec : ∀ x, test x = true ↔ f x = c) (t : Tuple (ZMod p) n) (miss : f t ≠ c) (i : Fin n) :
    axisCoefficient p test t i = f (Pi.single i 1) / (c-f t) := by
  let b := f (Pi.single i 1)
  have gap : c-f t ≠ 0 := sub_ne_zero.mpr miss.symm
  have probe (a : ZMod p) : test (t+a • Pi.single i 1) = true ↔ a*b = c-f t := by
    rw [spec,map_add,map_smul,smul_eq_mul,eq_sub_iff_add_eq,add_comm]
  unfold axisCoefficient
  by_cases zero : b = 0
  · have dead (a : ZMod p) : ¬ test (t+a • Pi.single i 1) = true := by
      intro h; exact gap (by simpa [zero] using ((probe a).mp h).symm)
    change _ = b / _; simp [dead,zero]
  · have hit (a : ZMod p) : test (t+a • Pi.single i 1) = true ↔ a = (c-f t)/b :=
      (probe a).trans (eq_div_iff zero).symm
    simp only [hit,Finset.sum_ite_eq',Finset.mem_univ,ite_true,inv_div]
    rfl

def recoverEquation (p : Nat) [Fact p.Prime] (test : Tuple (ZMod p) n → Bool) (t : Tuple (ZMod p) n) :
    Row (ZMod p) n :=
  let coeff := Vector.ofFn (axisCoefficient p test t)
  ⟨coeff,1+(Row.mk coeff 0).dot t⟩

/-- The computed dense row represents the original membership predicate on
every parameter vector. Its coefficients need only axis queries, even when
the excluded base point is nonzero. -/
theorem recoverEquation_correct (p : Nat) [Fact p.Prime] (test : Tuple (ZMod p) n → Bool)
    (f : Module.Dual (ZMod p) (Tuple (ZMod p) n)) (c : ZMod p)
    (spec : ∀ x, test x = true ↔ f x = c) (t : Tuple (ZMod p) n) (miss : f t ≠ c)
    (x : Tuple (ZMod p) n) :
    (recoverEquation p test t).dot x = (recoverEquation p test t).rhs ↔ test x = true := by
  let gap := c-f t
  have nz : gap ≠ 0 := sub_ne_zero.mpr miss.symm
  let l : Module.Dual (ZMod p) (Tuple (ZMod p) n) := gap⁻¹ • f
  have eqn : axisCoefficient p test t = fun i => l (Pi.single i 1) := by
    funext i; rw [axisCoefficient_eq p test f c spec t miss]; simp [l,gap,div_eq_inv_mul]
  have eval (y) : (Row.mk (Vector.ofFn (axisCoefficient p test t)) 0).dot y = f y / gap := by
    rw [eqn]
    change (functionalRow l t).dot y = _
    rw [dot_functionalRow]; simp [l,div_eq_inv_mul]
  change (Row.mk (Vector.ofFn (axisCoefficient p test t)) 0).dot x =
    1 + (Row.mk (Vector.ofFn (axisCoefficient p test t)) 0).dot t ↔ _
  rw [eval x,eval t,spec,← div_self nz,← add_div,div_left_inj' nz]
  change f x = c-f t+f t ↔ _; rw [sub_add_cancel]

theorem axis_query_count (n p : Nat) [Fact p.Prime] :
    (Finset.univ : Finset (Fin n × ZMod p)).card = n*p := by simp

/-- For a total labelled weakening a single hit and a single miss suffice to
apply equation recovery to its zero-fibre membership predicate. -/
theorem recover_zero_fibre (p : Nat) [Fact p.Prime] (R : Tuple (ZMod p) n → ZMod p → Prop)
    (total : ∀ x, ∃ z, R x z) (heap : ∀ {x y t a b c}, R x a → R y b → R t c → R (x-y+t) (a-b+c))
    (test : Tuple (ZMod p) n → Bool) (correct : ∀ x, test x = true ↔ R x 0)
    {u t} (hit : R u 0) (miss : ¬ R t 0) (x) :
    (recoverEquation p test t).dot x = (recoverEquation p test t).rhs ↔ R x 0 := by
  rcases prime_zero_hyperplane p R total heap with none | all | ⟨f,c,_,h⟩
  · exact (none u hit).elim
  · exact (miss (all t)).elim
  · exact (recoverEquation_correct p test (f.toZModLinearMap p) c (fun y => (correct y).trans (h y))
      t (fun e => miss ((h t).mpr e)) x).trans (correct x)

end ZhukCSP.Gaussian
