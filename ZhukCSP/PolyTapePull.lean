import ZhukCSP.PolyTapeRow

namespace ZhukCSP.PolyFieldTape

open PolyLaws PolyLaws.Parameters PolyMixed PolyCoordinate Search Gaussian
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

variable {p : Nat}

def difference [Fact p.Prime] (alu : Arithmetic p) (book : List (ZMod p)) (x y : Digit p) : ZMod p × Nat :=
  let sub := applyROM alu.minus x y
  let out := loadDigit book sub.1
  (out.1,sub.2+out.2+1)

theorem difference_ok [Fact p.Prime] (x y : Digit p) :
    (difference (arithmetic p) (decoder p) x y).1 = value x-value y := by
  simp only [difference,loadDigit_spec,arithmetic,(applyROM_spec (p := p) (·-·) _ _).1]

theorem difference_bits [Fact p.Prime] (x y : Digit p) :
    (difference (arithmetic p) (decoder p) x y).2 ≤ 8*p+1 := by
  have a := applyROM_bound (p := p) (·-·) x y
  have b := (applyROM (build (p := p) (·-·)) x y).1.property
  simp only [difference,arithmetic,loadDigit_spec]; omega

def pullRow (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i)) :
    Row (ZMod (P.p i)) (P.dim i) × Nat :=
  let a := storeInput r.coeff.get (List.finRange (L.width i))
  let origin := sampleDot L c 0 i a.1
  let cells := Vector.ofFn fun j : Fin (P.dim i) =>
    let z := sampleDot L c (unitAt i j) i a.1
    let sub := difference (c.alu i) (c.decoded i) z.1 origin.1
    (sub.1,z.2+sub.2+3)
  let rhs := storeDigit r.rhs
  let out := difference (c.alu i) (c.decoded i) rhs.1 origin.1
  (⟨cells.map Prod.fst,out.1⟩,a.2+origin.2+rhs.2+out.2+1+∑ j : Fin (P.dim i), (cells.get j).2)

private theorem vectorAt (f : Fin k → A) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _; rw [Vector.getElem_ofFn]

theorem pullRow_ok (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i)) :
    (pullRow L c i r).1 = L.pull i r := by
  let a := storeInput r.coeff.get (List.finRange (L.width i))
  have repr : a.1.map value = List.ofFn r.coeff.get := by rw [storeInput_ok,List.ofFn_eq_map]
  rw [L.pull_result]; simp only [pullRow,c.alu_ok,c.decoded_ok,difference_ok,storeDigit_ok]
  congr 1
  · apply Vector.ext; intro j hj
    simp only [Vector.getElem_map,Vector.getElem_ofFn]
    exact congrArg₂ (·-·) (sampleDot_ok L c _ i _ r repr) (sampleDot_ok L c 0 i _ r repr)
  · rw [sampleDot_ok _ _ _ _ _ r repr]

theorem pullRow_bits (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) (r : Row (ZMod (P.p i)) (L.width i))
    (cap : c.Bounded B fuel) (dim : ∀ h, P.dim h ≤ B) (pr : ∀ h, P.p h ≤ B) (width : L.width i ≤ B) :
    (pullRow L c i r).2 ≤ 250*(B+1)^6 := by
  let a := storeInput r.coeff.get (List.finRange (L.width i))
  have repr := storeInput_ok r.coeff.get (List.finRange (L.width i))
  have len : a.1.length = L.width i := by simpa [a] using congrArg List.length repr
  let origin := sampleDot L c 0 i a.1
  let eval (j : Fin (P.dim i)) := sampleDot L c (unitAt i j) i a.1
  have coeff := storeInput_bits r.coeff.get (List.finRange (L.width i))
  rw [List.length_finRange] at coeff
  have sample (x) := sampleDot_bits L c x i a.1 cap dim pr width (len.le.trans width)
  have lim := pr i
  have grow : B+1 ≤ (B+1)^5 := by simpa using Nat.pow_le_pow_right (Nat.zero_lt_succ B) (by decide : 1 ≤ 5)
  have one (j : Fin (P.dim i)) : (eval j).2+(difference (arithmetic _) (decoder _) (eval j).1 origin.1).2+3 ≤ 176*(B+1)^5 := by
    have v : (eval j).2 ≤ _ := sample (unitAt i j)
    have w := difference_bits (eval j).1 origin.1
    omega
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have sumB := sum.trans (Nat.mul_le_mul_right _ (dim i))
  have orig : origin.2 ≤ _ := sample 0
  have rhs := storeDigit_bits r.rhs
  have sub := difference_bits (storeDigit r.rhs).1 origin.1
  have cost := Nat.mul_le_mul width (Nat.add_le_add_right (Nat.mul_le_mul_left 12 lim) 5)
  simp only [pullRow,vectorAt,c.alu_ok,c.decoded_ok]
  dsimp only [eval,origin,a] at sumB orig sub
  apply (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add coeff orig) rhs) sub) 1) sumB).trans
  have rd := Nat.add_le_add_right (Nat.mul_le_mul_left 12 lim) 2
  have op := Nat.add_le_add_right (Nat.mul_le_mul_left 8 lim) 1
  have small : B*(12*B+5)+1+164*(B+1)^5+(12*B+2)+(8*B+1)+1+B*(176*(B+1)^5) ≤ 250*(B+1)^6 := by ring_nf; omega
  omega

end ZhukCSP.PolyFieldTape
