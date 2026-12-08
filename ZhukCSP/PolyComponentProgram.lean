import ZhukCSP.PolyCrucialProgram

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolyCoordinate PolyCheckTuple PolyWeakening PolyMixed
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def componentCut (L : Layout P) (qs : Input n d) (u : Fin n) (t : Space P.p P.dim) :
    NetworkProgram n d (Refinement P.p P.dim) := do
  if ← component qs D (fun _ _ => true) u then
    let rows ← visit (fun i => do
      let sys ← sweep (fun I y => component qs D (selectMask (L.scalar i) I y) u)
      return (L.rows i sys).map (fun row => (⟨i,row⟩ : Learned P.p P.dim))) (List.finRange P.blocks)
    match rows.flatten.find? (fun r => decide (r.2.dot (t r.1) ≠ r.2.rhs)) with
    | none => return .full
    | some r => return .cut r t
  else return .empty

theorem componentCut_value (o : Query n d → Bool) (L : Layout P) (qs : Input n d) (u) (t) :
    value o (componentCut L qs u t) = L.refineAt (Function.curry o) qs u t := by
  let ans := L.componentSystem (Function.curry o) qs u
  have flag : check (Function.curry o) qs D (fun _ _ => true) u = ans.1 := rfl
  unfold componentCut Layout.refineAt
  simp only [value_bind,component_value,flag]
  by_cases live : ans.1 = true
  · rw [ite_eq_left live,ite_eq_left (show (L.componentSystem (Function.curry o) qs u).1 = true from live)]
    simp only [value_bind,value_visit,sweep_value,component_value,value_pure]
    change value o (match ans.2.find? _ with | none => pure _ | some r => pure (Refinement.cut r t)) =
      (match ans.2.find? _ with | some r => Refinement.cut r t | none => Refinement.full)
    split <;> rename_i h <;> rw [h] <;> rfl
  · rw [ite_eq_right live,ite_eq_right (show ¬ (L.componentSystem (Function.curry o) qs u).1 = true from live)]
    rfl

theorem componentCut_fits {ok : Query n d → Prop} (L : Layout P) (qs : Input n d) (u t)
    (legal : ∀ mask a, (u,a) ∈ D → ok (qs,part qs D mask (u,a)))
    (width : ∀ i, L.width i ≤ B) (pr : ∀ i, P.p i ≤ B) :
    Fits ok 0 (d+P.blocks*(d+B*((B+1)*d+B*B*d))) (componentCut L qs u t) := by
  unfold componentCut; apply (component_fits qs D _ u (legal _)).bind (b' := 0)
  intro live; cases live with
  | false => constructor
  | true =>
    apply Fits.bind (b := 0) (b' := 0) (q' := 0)
    · apply (fits_visit (b := 0) (c := d+B*((B+1)*d+B*B*d)) _ _ _).mono (by simp) (by simp)
      intro i _
      have h := sweep_fits (fun I y => component qs D (selectMask (L.scalar i) I y) u)
        (fun I y => component_fits qs D _ u (legal _))
      have size := Nat.add_le_add_left (Nat.mul_le_mul (width i)
          (Nat.add_le_add (Nat.mul_le_mul_right d (Nat.add_le_add_right (width i) 1))
            (Nat.mul_le_mul_right d (Nat.mul_le_mul (width i) (pr i))))) d
      exact (h.mono (by rfl) size).bind (b' := 0) (q' := 0) (fun _ => Fits.result _)
    · intro _; split <;> constructor

end ZhukCSP.PolyMeter
