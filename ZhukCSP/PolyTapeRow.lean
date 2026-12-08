import ZhukCSP.PolyCoordinateTape
import ZhukCSP.PolyPullbackEquation

namespace ZhukCSP.PolyFieldTape

open PolyLaws PolyLaws.Parameters PolyMixed Search Gaussian

def gather (f : A → B × Nat) : List A → List B × Nat
  | [] => ([],1)
  | a::as => let cell := f a; let rest := gather f as; (cell.1::rest.1,cell.2+rest.2+2)

theorem gather_ok (f : A → B × Nat) (xs : List A) : (gather f xs).1 = xs.map (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [gather,ih]

theorem gather_bits (f : A → B × Nat) (xs : List A) (bound : ∀ a, (f a).2 ≤ cap) :
    (gather f xs).2 ≤ 1+xs.length*(cap+2) := by
  induction xs with
  | nil => simp [gather]
  | cons x xs ih => simp only [gather,List.length_cons,Nat.succ_mul]; have := bound x; omega

variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def cell (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks) (j : Fin (L.width i)) :=
  let l := L.address i j
  let rd := c.read x l.1 l.2
  let word := storeDigit (ZMod.ringEquivCongr (L.modulus i j) rd.1)
  (word.1,rd.2+word.2+2)

theorem cell_ok (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks) (j : Fin (L.width i)) :
    value (cell L c x i j).1 = L.output x i j := by simp only [cell,storeDigit_ok,c.read_ok,Layout.output]

theorem cell_bits (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks) (j : Fin (L.width i))
    (cap : c.Bounded B fuel) (dim : ∀ h, P.dim h ≤ B) (pr : ∀ h, P.p h ≤ B) :
    (cell L c x i j).2 ≤ 144*(B+1)^4 := by
  let l := L.address i j
  have rd := c.read_bits x l.1 l.2 cap dim pr
  have wd := storeDigit_bits (ZMod.ringEquivCongr (L.modulus i j) (c.read x l.1 l.2).1)
  have pos : B+1 ≤ (B+1)^4 := by simpa using Nat.pow_le_pow_right (Nat.zero_lt_succ B) (by decide : 1 ≤ 4)
  have := pr i
  dsimp only [l] at rd wd; change _+_+2 ≤ _; omega

def sampleDot (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks)
    (a : List (Digit (P.p i))) :=
  let ys := gather (cell L c x i) (List.finRange (L.width i))
  let out := dot (c.alu i) a ys.1
  (out.1,ys.2+out.2)

theorem sampleDot_ok (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks)
    (a : List (Digit (P.p i))) (r : Row (ZMod (P.p i)) (L.width i)) (repr : a.map value = List.ofFn r.coeff.get) :
    value (sampleDot L c x i a).1 = r.dot (L.output x i) := by
  simp only [sampleDot,c.alu_ok,dot_spec,gather_ok,List.map_map,Function.comp_def,cell_ok,repr]
  rw [← List.ofFn_eq_map,dot_ofFn]; rfl

theorem sampleDot_bits (L : Layout P) (c : Coordinates P) (x : Space P.p P.dim) (i : Fin P.blocks)
    (a : List (Digit (P.p i))) (cap : c.Bounded B fuel) (dim : ∀ h, P.dim h ≤ B)
    (pr : ∀ h, P.p h ≤ B) (width : L.width i ≤ B) (length : a.length ≤ B) :
    (sampleDot L c x i a).2 ≤ 164*(B+1)^5 := by
  let ys := gather (cell L c x i) (List.finRange (L.width i))
  have cells := gather_bits _ (List.finRange (L.width i)) (fun j => cell_bits L c x i j cap dim pr)
  have arith := dot_bits a ys.1
  rw [List.length_finRange] at cells
  change ys.2 ≤ _ at cells
  simp only [sampleDot,c.alu_ok]
  have a1 : (a.length+1)*(12*P.p i+2) ≤ (B+1)*(12*B+2) := by gcongr; apply pr
  have b1 := Nat.mul_le_mul_right (144*(B+1)^4+2) width
  nlinarith only [cells,arith,a1,b1,Nat.zero_le B]

end ZhukCSP.PolyFieldTape
