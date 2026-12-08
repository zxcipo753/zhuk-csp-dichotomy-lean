import ZhukCSP.PolyTapePull
import ZhukCSP.PolySweepReturns
import ZhukCSP.PolyPaidLinear

namespace ZhukCSP.PolyFieldTape

open Search PolyMeter PolyMeter.Program PolyLaws PolyLaws.Parameters PolyMixed PolyCoordinate PolyCheckTuple PolyWeakening Gaussian
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def pullRows (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) :
    Option (List (Row (ZMod (P.p i)) (L.width i))) → List (Row (ZMod (P.p i)) (P.dim i)) × Nat
  | none => ([⟨Vector.replicate _ 0,1⟩],P.dim i+2)
  | some rs => gather (pullRow L c i) rs

theorem pullRows_ok (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) (rs) :
    (pullRows L c i rs).1 = L.rows i rs := by
  cases rs <;> first | rfl | simp only [pullRows,gather_ok,pullRow_ok,Layout.rows]

theorem pullRows_bits (L : Layout P) (c : Coordinates P) (i : Fin P.blocks) (rs)
    (cap : c.Bounded B fuel) (dim : ∀ h, P.dim h ≤ B) (pr : ∀ h, P.p h ≤ B) (width : L.width i ≤ B)
    (length : (rs.getD []).length ≤ L.width i) : (pullRows L c i rs).2 ≤ 254*(B+1)^7 := by
  cases rs with
  | none => have := dim i; change _+2 ≤ _; ring_nf; omega
  | some ys =>
    have h := gather_bits _ ys (fun r => pullRow_bits L c i r cap dim pr width)
    have count : ys.length ≤ B := length.trans width
    have prod := Nat.mul_le_mul_right (250*(B+1)^6+2) count
    exact (h.trans (Nat.add_le_add_left prod 1)).trans (by ring_nf; omega)

def fibreComponents (L : Layout P) (c : Coordinates P) (qs : Input n d) (u : Fin n) (t : Space P.p P.dim) :
    NetworkProgram n d (Refinement P.p P.dim) := do
  if ← component qs D (fun _ _ => true) u then
    let rows ← visit (fun i => do
      let sys ← sweep (fun I y => component qs D (selectMask (L.scalar i) I y) u)
      let out := pullRows L c i sys
      charge out.2 (fun _ => pure (out.1.map (fun row => (⟨i,row⟩ : Learned P.p P.dim))))) (List.finRange P.blocks)
    match rows.flatten.find? (fun r => decide (r.2.dot (t r.1) ≠ r.2.rhs)) with
    | none => return .full
    | some r => return .cut r t
  else return .empty

private theorem eraseVisit (g : A → Program Q B) (xs : List A) :
    (visit g xs).erase = visit (fun a => (g a).erase) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [visit,erase_bind,ih,erase_pure]

theorem fibreComponents_erase (L : Layout P) (c : Coordinates P) (qs : Input n d) (u : Fin n) (t : Space P.p P.dim) :
    (fibreComponents L c qs u t).erase = (componentCut L qs u t).erase := by
  simp only [fibreComponents,componentCut,erase_bind]; congr 1; funext hit; cases hit with
  | false => rfl
  | true =>
    simp only [↓reduceIte,erase_bind,eraseVisit,erase_charge,pullRows_ok]; rfl

private theorem withinVisit (g : A → Program Q B) (xs : List A) (h : ∀ a, Within b (g a)) :
    Within (xs.length*b) (visit g xs) := by
  induction xs with
  | nil => constructor
  | cons a xs ih =>
    simp only [visit,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*b)]
    apply (h a).bind; intro x
    exact (ih.bind (c := 0) (fun _ => Within.result _)).mono (by omega)

theorem fibreComponents_bits (L : Layout P) (c : Coordinates P) (qs : Input n d) (u : Fin n) (t : Space P.p P.dim)
    (cap : c.Bounded B fuel) (dim : ∀ h, P.dim h ≤ B) (pr : ∀ h, P.p h ≤ B) (width : ∀ i, L.width i ≤ B) :
    Within (P.blocks*(254*(B+1)^7)) (fibreComponents L c qs u t) := by
  let b := 254*(B+1)^7
  unfold fibreComponents
  apply ((component_local ..).bind (c := P.blocks*b) _).mono (by dsimp only [b]; omega)
  intro hit; cases hit with
  | false => constructor
  | true =>
    apply (Within.bind (b := P.blocks*b) (c := 0) _ _).mono (by omega)
    · conv => arg 1; rw [← (List.length_finRange : (List.finRange P.blocks).length = P.blocks)]
      apply withinVisit; intro i
      let f := fun I y => component qs D (selectMask (L.scalar i) I y) u
      have pass := (sweep_fits (ok := fun _ => True) f (fun I y => component_fits _ _ _ _ (fun _ _ => trivial))).within
      apply (pass.bind_ensures (c := b) (sweep_ensures f) _).mono (by omega)
      intro sys number
      exact Within.spend (b := 0) (Within.result _) (by have := pullRows_bits L c i sys cap dim pr (width i) number; dsimp only [b]; omega)
    · intro rows; split <;> constructor

end ZhukCSP.PolyFieldTape
