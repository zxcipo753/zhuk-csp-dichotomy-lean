import ZhukCSP.PolyFixedFuel

namespace ZhukCSP.PolyMeter

open Search PolyWeakening

/-- Input rows are explicit symbol and variable identifiers. Relation bits
come from the fixed template's characteristic tables. Inspecting a row
copies its scope and visits the local tuple table in lexicographic order. -/
def inputWord (n m d k : Nat) := 16*(1+Nat.log2 ((n+m+1)*(d+k+2)+(d+1)^k+1))

theorem input_word_bound (n m d k : Nat) :
    inputWord n m d k ≤ 16*(d+k+2+(d+1)^k+3)*(n+m+1) := by
  let S := n+m+1
  let K := d+k+2+(d+1)^k+3
  have small := Nat.log2_le_self (S*(d+k+2)+(d+1)^k+1)
  have growth := Nat.le_mul_of_pos_right ((d+1)^k+3) (show 0 < S from Nat.zero_lt_succ _)
  have eqn : K*S = S*(d+k+2)+((d+1)^k+3)*S := by dsimp only [K]; ring
  rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
  change 1+Nat.log2 (S*(d+k+2)+(d+1)^k+1) ≤ K*S
  rw [eqn]; omega

def readInput (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (word : Nat) : List I.Row → Input n d × Nat
  | [] => ([],word)
  | j :: rest =>
    let q := atomTable T rel (I.atom j)
    let tail := readInput T rel I word rest
    let transfers := (q.arity+2)*((d+1)^q.arity+1)
    (q :: tail.1,transfers*word+tail.2)

theorem input_result (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (word) (rs : List I.Row) :
    (readInput T rel I word rs).1 = compileInstance T rel I rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [readInput,compileInstance,List.map_cons]; rw [ih]; rfl

def readRate (d k : Nat) := ((k+2)*((d+1)^k+1)+1)*(16*(d+k+2+(d+1)^k+3))

theorem input_cost (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (rs : List I.Row) :
    let k := signatureArity S
    (readInput T rel I (inputWord n rs.length d k) rs).2 ≤ readRate d k*(n+rs.length+1)^2 := by
  intro k
  let S := n+rs.length+1
  let A := (k+2)*((d+1)^k+1)
  let word := inputWord n rs.length d k
  have rows : ∀ us : List I.Row, (readInput T rel I word us).2 ≤ us.length*(A*word)+word := by
    intro us; induction us with
    | nil => simp [readInput]
    | cons j us ih =>
      have ar := compiled_arity T rel I [j] (atomTable T rel (I.atom j)) (by simp [compileInstance])
      have t := Nat.mul_le_mul (Nat.add_le_add_right ar 2)
        (Nat.add_le_add_right (Nat.pow_le_pow_right (Nat.zero_lt_succ d) ar) 1)
      have h := Nat.mul_le_mul_right word t
      simp only [readInput,List.length_cons]; rw [Nat.succ_mul us.length]
      exact (Nat.add_le_add h ih).trans_eq (by
        change A*word+(us.length*(A*word)+word) = us.length*(A*word)+A*word+word
        omega)
  have pos : 1 ≤ S := Nat.zero_lt_succ _
  let K := d+k+2+(d+1)^k+3
  have space : word ≤ 16*K*S := input_word_bound n rs.length d k
  calc
    _ ≤ rs.length*(A*word)+word := rows rs
    _ ≤ (A+1)*S*word := by
      rw [Nat.succ_mul,add_mul,mul_right_comm A S word]
      have x := Nat.mul_le_mul_left (A*word) (show rs.length ≤ S by dsimp [S]; omega)
      have y := Nat.le_mul_of_pos_left word pos
      rw [Nat.mul_comm rs.length]; omega
    _ ≤ (A+1)*S*(16*K*S) := Nat.mul_le_mul_left _ space
    _ = _ := by change _ = ((A+1)*(16*K))*S^2; ring

/-- An explicit vocabulary may use a linear scan to decode a symbol. It
also supplies the one-time maximum-arity scan when the row list is empty. -/
def vocabulary (S : Signature) := Fintype.card S.Sym+1

theorem input_scale (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (I : Instance S (Fin n)) (unit word : Nat) (rs : List I.Row) :
    (readInput T rel I (unit*word) rs).2 = unit*(readInput T rel I word rs).2 := by
  induction rs with
  | nil => rfl
  | cons j js ih => simp only [readInput,ih,mul_add]; ring

end ZhukCSP.PolyMeter
