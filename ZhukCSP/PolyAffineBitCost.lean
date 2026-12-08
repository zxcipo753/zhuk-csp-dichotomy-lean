import ZhukCSP.PolyBitCost

namespace ZhukCSP.PolyAffine

open Gaussian PolyBitCost

variable {S : Signature} {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime]

def localWidth (a : Atom S (Fin n)) (j : Nat) : Nat := match a with
  | .rel r _ => S.ar r * j
  | .eq _ _ => 2

/-- Dense scatter scans the local columns for each global column. Its
inner step fetches and compares scope indices, fetches a coefficient,
adds in the field, and writes the accumulator. The terminal slot covers
the right hand side and row-list bookkeeping. -/
def assemble (L : Language S p dim) (i : Fin k) (c : Prices) :
    List (Atom S (Fin n)) → List (Row (ZMod (p i)) (n*dim i)) × Nat
  | [] => ([],1)
  | a :: rest =>
    let rows := atomRows L a i
    let tail := assemble L i c rest
    let work := (rows.length+1)*(n*dim i+1)*(localWidth a (dim i)+1)*(2*c.unit)
    (rows ++ tail.1,work+tail.2)

theorem assemble_rows (L : Language S p dim) (i c) (qs : List (Atom S (Fin n))) :
    (assemble L i c qs).1 = system L qs i := by
  induction qs with
  | nil => rfl
  | cons a qs ih => simp only [assemble,ih,system,List.flatMap_cons]

theorem assemble_bound (L : Language S p dim) (i c B) (qs : List (Atom S (Fin n)))
    (size : ∀ a ∈ qs, (atomRows L a i).length ≤ B ∧ localWidth a (dim i) ≤ B) :
    (assemble L i c qs).2 ≤ qs.length*((B+1)*(n*dim i+1)*(B+1)*(2*c.unit))+1 ∧
    (assemble L i c qs).1.length ≤ qs.length*B := by
  induction qs with
  | nil => simp [assemble]
  | cons a qs ih =>
    obtain ⟨rows,width⟩ := size a (by simp)
    obtain ⟨cost,count⟩ := ih (fun z hz => size _ (List.mem_cons_of_mem _ hz))
    simp only [assemble,List.length_cons,List.length_append]
    rw [Nat.succ_mul qs.length,Nat.succ_mul qs.length]
    have work := Nat.mul_le_mul_right (2*c.unit) (Nat.mul_le_mul
      (Nat.mul_le_mul_right (n*dim i+1) (Nat.add_le_add_right rows 1)) (Nat.add_le_add_right width 1))
    exact ⟨by omega,by omega⟩

/-- Common fixed-width address format for input, compiled rows and the
elimination workspace. B bounds the fixed template's local dimensions,
primes and number of equations emitted by one atom. -/
def block (L : Language S p dim) (B : Nat) (qs : List (Atom S (Fin n))) (i : Fin k) :=
  let c : Prices := ⟨addressBits B (n*B) (qs.length*B),valueBits B⟩
  let rows := assemble L i c qs
  let ans := machine c (n*dim i) rows.1
  (ans.1,rows.2 + ans.2)

theorem block_correct (L : Language S p dim) (B) (qs : List (Atom S (Fin n))) (i) :
    (block L B qs i).1 = true ↔ ∃ x, Satisfies (system L qs i) x := by
  unfold block; rw [machine_correct,assemble_rows]

theorem block_bound (L : Language S p dim) (B) (qs : List (Atom S (Fin n))) (i)
    (size : ∀ a ∈ qs, (atomRows L a i).length ≤ B ∧ localWidth a (dim i) ≤ B) (dimBound : dim i ≤ B) :
    (block L B qs i).2 ≤ 8192*(B+1)^6*(n+qs.length+1)^5 := by
  let r := qs.length
  let c : Prices := ⟨addressBits B (n*B) (r*B),valueBits B⟩
  let M := (B+1)*(n+r+1)
  have dn : n*dim i+1 ≤ M := by dsimp [M]; nlinarith [Nat.mul_le_mul_left n dimBound]
  have rn : r*B+1 ≤ M := by dsimp [M]; nlinarith
  have rb : r ≤ M := by dsimp [M]; nlinarith
  have bb : B+1 ≤ M := by dsimp [M]; nlinarith
  have dn' : n*B+1 ≤ M := by dsimp [M]; nlinarith
  have pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  have price : c.unit ≤ 2048*M^2 := by
    have log := Nat.log2_le_self (4*(r*B+1)*(n*B+1)+4*(B+1)^2+1)
    have val := Nat.log2_le_self B
    dsimp [c,Prices.unit,Prices.cell,Prices.field,Prices.test,Prices.transfer,addressBits,valueBits]
    nlinarith only [log,val,Nat.mul_le_mul rn dn',Nat.pow_le_pow_left bb 2,bb,
      Nat.one_le_pow 2 M pos,Nat.le_self_pow (by decide : 2 ≠ 0) M]
  obtain ⟨cost,len⟩ := assemble_bound L i c B qs size
  have gauss := machine_bound c (n*dim i) (assemble L i c qs).1
  have elim : (machine c (n*dim i) (assemble L i c qs).1).2 ≤ 2048*M^5 := by
    calc
      _ ≤ _ := gauss
      _ ≤ (M*M^2)*(2048*M^2) := Nat.mul_le_mul (Nat.mul_le_mul
        ((Nat.add_le_add_right len 1).trans rn) (Nat.pow_le_pow_left dn 2)) price
      _ = _ := by ring
  have compiling : (assemble L i c qs).2 ≤ 4096*(B+1)^2*M^4+1 := by
    apply cost.trans; apply Nat.add_le_add_right
    calc
      _ ≤ M*((B+1)*M*(B+1)*(2*(2048*M^2))) := by gcongr
      _ = _ := by ring
  change (assemble L i c qs).2 + _ ≤ _
  calc
    _ ≤ (4096*(B+1)^2*M^4+1)+2048*M^5 := Nat.add_le_add compiling elim
    _ ≤ _ := by dsimp [M,r]; ring_nf; omega

end ZhukCSP.PolyAffine
