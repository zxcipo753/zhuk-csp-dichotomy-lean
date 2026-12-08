import ZhukCSP.PolyQueryPreparation
import ZhukCSP.PolyFrameTransfer

namespace ZhukCSP.PolyMeter

open Search Program PolySolve PolyWeakening
variable {T : Template S (Fin d)}

private def setupCharge (C : PolyPreprocess.Catalog d) (k : Nat) (qs : Input n d) (_ : State n d) :=
  Kernel.setup.schedule.bits (extent C k n qs.length)

private def solveRate (C : PolyPreprocess.Catalog d) (k : Nat) :=
  let a := scale d k+1
  (1+a*(9+a*12))*stageRate C k

private theorem setup_budget (C : PolyPreprocess.Catalog d) (k : Nat) (qs : Input n d) (D : State n d) :
    setupCharge C k qs D + (D.card+1)*passBits C k n qs.length ≤ solveRate C k*(n+qs.length+1)^26 := by
  let S := n+qs.length+1
  let B := frameSize n qs.length d k
  let a := scale d k+1
  have count := (domain_slots D).trans (frame_bounds n qs.length d k).1
  have small : B+1 ≤ a*S := by dsimp [B,a,S,frameSize]; rw [Nat.succ_mul]; omega
  have rounds : D.card+1 ≤ a*S := (Nat.add_le_add_right count 1).trans small
  have per : 9+(B+1)*12 ≤ (9+a*12)*S := by
    have c := Nat.mul_le_mul_right 12 small
    have s : 9 ≤ 9*S := Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    exact (Nat.add_le_add s c).trans_eq (by ring)
  have unit : stageRate C k*S^24 ≤ stageRate C k*S^26 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))
  calc
    _ ≤ stageRate C k*S^24 + (a*S)*(((9+a*12)*S)*(stageRate C k*S^24)) :=
      Nat.add_le_add (instruction_le C k n qs.length .setup)
        (Nat.mul_le_mul rounds (Nat.mul_le_mul_right _ per))
    _ ≤ stageRate C k*S^26 + (a*S)*(((9+a*12)*S)*(stageRate C k*S^24)) := Nat.add_le_add_right unit _
    _ = _ := by change _ = (1+a*(9+a*12))*stageRate C k*S^26; ring

def frameCharge (C : PolyPreprocess.Catalog d) (k : Nat) (qs : Input n d) (D : State n d) :=
  copyBits qs D k + setupCharge C k qs D

private def basicRate (C : PolyPreprocess.Catalog d) (k : Nat) := copyRate d k + solveRate C k

private theorem basic_budget (C : PolyPreprocess.Catalog d) (k : Nat) (qs : Input n d) (D : State n d) (ar : ArityBound k qs) :
    frameCharge C k qs D + (D.card+1)*passBits C k n qs.length ≤ basicRate C k*(n+qs.length+1)^26 := by
  let S := n+qs.length+1
  have copy : copyBits qs D k ≤ copyRate d k*S^26 :=
    (copy_bound qs D ar).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 1 ≤ S from Nat.zero_lt_succ _) (by decide : 2 ≤ 26)))
  calc
    _ = copyBits qs D k + (setupCharge C k qs D + (D.card+1)*passBits C k n qs.length) := Nat.add_assoc .. 
    _ ≤ copyRate d k*S^26 + solveRate C k*S^26 := Nat.add_le_add copy (setup_budget C k qs D)
    _ = _ := (Nat.add_mul ..).symm

def levelRate (C : PolyPreprocess.Catalog d) (k : Nat) := basicRate C k+branching d k*queryRate C k

def preparedBits (C : PolyPreprocess.Catalog d) (k n m : Nat) :=
  passBits C k n m+domainCalls (frameSize n m d k)*queryPrice C k n m

theorem frame_budget (C : PolyPreprocess.Catalog d) (k : Nat) (qs : Input n d) (D : State n d) (ar : ArityBound k qs) :
    frameCharge C k qs D + (D.card+1)*preparedBits C k n qs.length ≤ levelRate C k*(n+qs.length+1)^26 := by
  let S := n+qs.length+1
  let B := frameSize n qs.length d k
  let q := queryPrice C k n qs.length
  have requests : (D.card+1)*domainCalls B ≤ localCalls B :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right ((domain_slots D).trans (frame_bounds n qs.length d k).1) 1)
  have cost := Nat.mul_le_mul (requests.trans (frame_calls n qs.length d k)) (query_bits C k n qs.length)
  have extra : ((D.card+1)*domainCalls B)*q ≤ (branching d k*queryRate C k)*S^26 := by
    apply cost.trans
    calc
      _ = (branching d k*queryRate C k)*S^20 := by dsimp [S]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))
  have combine (f h b c p : Nat) : f+h*(b+c*p) = (f+h*b)+(h*c)*p := by ring
  calc
    _ = (frameCharge C k qs D + (D.card+1)*passBits C k n qs.length) + ((D.card+1)*domainCalls B)*q := combine ..
    _ ≤ basicRate C k*S^26 + (branching d k*queryRate C k)*S^26 := Nat.add_le_add (basic_budget C k qs D ar) extra
    _ = _ := (Nat.add_mul ..).symm

def measured (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k : Nat) (qs : Input n d) (D : State n d) : Bool × Nat :=
  execute (preparedDomain C cert k) (frameCharge C k) (recursionRank (arityOf qs) qs D+1) (qs,D)

theorem measured_result (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (k : Nat) (qs : Input n d) (D : State n d) :
    (measured C cert k qs D).1 = decideTables C cert [] qs D :=
  execute_value C cert _ (fun o => prepared_value o C cert k) _ _ _

def exponent (d k : Nat) := 26+7*depth d k

/-- The largest coefficient among the finitely many possible recursion
depths for this fixed template. -/
def constant (C : PolyPreprocess.Catalog d) (k : Nat) := (Finset.range (depth d k+1)).sup
  (coefficient d k (levelRate C k) 26)

theorem measured_cost (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (qs : Input n d) (D : State n d)
    (arity : ArityBound k qs) :
    (measured C cert k qs D).2 ≤ constant C k*(n+qs.length+1)^(exponent d k) := by
  let h := recursionRank (arityOf qs) qs D+1
  have limit := execution_polynomial (preparedDomain C cert k) (frameCharge C k) (levelRate C k) 26
    (fun Q E ar => (Nat.le_add_right _ _).trans (frame_budget C k Q E ar)) (fun Q E bound => by
      refine ⟨(E.card+1)*preparedBits C k n Q.length,?_,frame_budget C k Q E bound⟩
      apply (passes_fits _ (fun F => prepare_fits (paidDomain_fits C cert Q F bound) (queryPrice C k n Q.length)) _ E).mono (by rfl)
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((domain_slots E).trans (frame_bounds n Q.length d k).1) 1))
    h (qs,D) arity
  have height : h ≤ depth d k := fuel_le qs D arity
  exact limit.trans (Nat.mul_le_mul (Finset.le_sup (f := coefficient d k (levelRate C k) 26)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le height)))
    (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Nat.add_le_add_left (Nat.mul_le_mul_left 7 height) 26)))

end ZhukCSP.PolyMeter
