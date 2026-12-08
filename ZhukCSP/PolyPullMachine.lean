import ZhukCSP.PolyParameterLayout

namespace ZhukCSP.PolyLaws.Parameters

open Gaussian

/-- The samples are the origin and unit parameters. Each summand reads a
coefficient and an output coordinate and performs a multiply and an add.
Cache the origin, then store each coefficient together with its work. -/
def pullMachine [Field K] (r : Row K a) (sample : Option (Fin b) → Tuple K a)
    (term finish : Nat) : Row K b × Nat :=
  let evaluate (j : Option (Fin b)) := ∑ t : Fin a, (r.coeff.get t * sample j t, term)
  let origin := evaluate none
  let cells := Vector.ofFn fun j : Fin b =>
    let v := evaluate (some j)
    (v.1-origin.1,v.2+finish)
  (⟨cells.map Prod.fst,r.rhs-origin.1⟩,origin.2+finish+∑ j : Fin b, (cells.get j).2)

theorem pullMachine_result [Field K] (r : Row K a) (sample : Option (Fin b) → Tuple K a)
    (term finish : Nat) :
    (pullMachine r sample term finish).1 =
      ⟨Vector.ofFn (fun j => r.dot (sample (some j))-r.dot (sample none)),r.rhs-r.dot (sample none)⟩ := by
  simp only [pullMachine,Row.dot]
  congr 1
  · ext i hi
    simp [Prod.fst_sum]
  · simp [Prod.fst_sum]

theorem pullMachine_bits [Field K] (r : Row K a) (sample : Option (Fin b) → Tuple K a)
    (term finish : Nat) :
    (pullMachine r sample term finish).2 = (b+1)*(a*term+finish) := by
  simp [pullMachine,Prod.snd_sum,Vector.get,Nat.succ_mul]
  omega

end ZhukCSP.PolyLaws.Parameters
