import ZhukCSP.PolyStageBudget
import ZhukCSP.PolyPullSchedule

namespace ZhukCSP.PolyMeter

open Search Program PolyLaws PolyLaws.Parameters PolySolve PolyIrreducibility PolyWeakening PolyMixed

@[simp] theorem Program.erase_charge (b) (a : Unit → Program Q A) : (charge b a).erase = (a ()).erase := rfl

def paidRegular (w : Op (Fin d) (m+2)) (W : Input n d) (k u : Nat) (D : State n d) :
    NetworkProgram n d (State n d) :=
  let z := cycle W k D
  charge z.2 fun _ => do
    if z.1 ≠ D then return z.1
    let E ← measuredProjection W k u D
    if E ≠ D then return E
    billed (Kernel.crucial.schedule.bits u) (fun _ => simultaneous w W D)

theorem regular_erase (w : Op (Fin d) (m+2)) (W : Input n d) (k u D) :
    (paidRegular w W k u D).erase = (regular w W D).erase := by
  simp only [paidRegular,regular,erase_charge,cycle_result]; split
  · rfl
  simp only [erase_bind,projection_erase]
  congr 1; funext F; split <;> rfl

theorem regular_within (C : PolyPreprocess.Catalog d) (m) (W : Input n d) (D : State n d)
    (ok : allowed n d k m (W,D)) :
    Within (4*allowance C k n m) (paidRegular C.apply W k (extent C k n m) D) := by
  let b := allowance C k n m
  apply Within.spend (b := 3*b)
  · split
    · constructor
    · apply (Within.bind (projection_within C m W D ok) (c := b) _).mono (by dsimp [b]; omega)
      intro F; split
      · constructor
      · exact within_billed _ (instruction_le C k n m _) (filter_local D _)
  · have := (cycle_cost W D ok.1).trans (cycle_le C m W D ok); dsimp [b]; omega

variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def paidSeparated (L : Layout P) (W : Input n d) (k width : Nat) (t : Space P.p P.dim) :
    NetworkProgram n d (LinearStep P) := do
  let E ← paidRegular w W k width D
  if E ≠ D then return .reduce E
  let root := rootSearch W D k
  charge (root.2+Kernel.graph.schedule.bits width) fun _ => do
    match root.1 with
    | some u => billed (Kernel.components.schedule.bits width) fun _ => do
        return .ofRefinement P (← componentCut L W u t)
    | none => billed (Kernel.components.schedule.bits width) fun _ => do
        match ← recover (fun x => request (W,P.pin x)) t with
        | none => return .answer false
        | some row => return .cut row t

theorem separated_erase (L : Layout P) (W : Input n d) (k width t) :
    (paidSeparated L W k width t).erase = (separated L W t).erase := by
  simp only [paidSeparated,separated,erase_bind,regular_erase]; congr 1; funext E; split
  · rfl
  simp only [erase_charge,rootSearch_result]; cases (List.finRange n).find? (PolyNonlinked.canSplit W D) <;> simp only [erase_bind,erase_billed]
  all_goals congr 1

theorem separated_within (C : PolyPreprocess.Catalog d) {D : State n d} {P : Parameters C.apply D}
    (L : Layout P) (m) (W : Input n d) (t) (ok : allowed n d k m (W,D)) :
    Within (6*allowance C k n m) (paidSeparated L W k (extent C k n m) t) := by
  let b := allowance C k n m
  unfold paidSeparated
  apply (Within.bind (regular_within C m W D ok) (c := 2*b) _).mono (by dsimp [b]; omega)
  intro E; split
  · constructor
  unfold charge
  apply Within.spend (b := b)
  · cases (rootSearch W D k).1 with
    | none =>
      apply within_billed _ (instruction_le C k n m .components)
      apply (learned_local P W t).bind (c := 0)
      intro r; cases r <;> constructor
    | some u =>
      apply within_billed _ (instruction_le C k n m .components)
      apply (componentCut_local L W u t).bind (c := 0)
      intro _; constructor
  · have := root_le C m W D ok; dsimp [b]; omega

end ZhukCSP.PolyMeter
