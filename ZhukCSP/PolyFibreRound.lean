import ZhukCSP.PolyFibrePruning
import ZhukCSP.PolyTapeComponent

set_option maxRecDepth 8192

namespace ZhukCSP.PolyFieldTape

open Search PolyMeter PolyMeter.Program PolyLaws PolyLaws.Parameters PolyMixed PolyWeakening PolySolve
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

def fibreSeparated (L : Layout P) (c : Coordinates P) (W : Input n d) (k width : Nat) (t : Space P.p P.dim) :
    NetworkProgram n d (LinearStep P) := do
  let E ← paidRegular w W k width D
  if E ≠ D then return .reduce E
  let root := rootSearch W D k
  charge (root.2+Kernel.graph.schedule.bits width) fun _ => do
    match root.1 with
    | some u => billed (Kernel.components.schedule.bits width) fun _ => do
        return .ofRefinement P (← fibreComponents L c W u t)
    | none => charge (Kernel.components.schedule.bits width) fun _ => do
        match ← translate c.prepareQuery (queryRecover P W t) with
        | none => return .answer false
        | some row => return .cut row t

theorem fibreSeparated_erase (L : Layout P) (c : Coordinates P) (W : Input n d) (k width t) :
    (fibreSeparated L c W k width t).erase = (separated L W t).erase := by
  rw [← separated_erase L W k width t]
  simp only [fibreSeparated,paidSeparated,erase_bind]; congr 1; funext E; split
  · rfl
  simp only [erase_charge]; cases (rootSearch W D k).1 with
  | some => simp only [erase_billed,erase_bind,fibreComponents_erase]
  | none => simp only [erase_charge,erase_billed,erase_bind,fibreRecover_erase]; rfl

theorem fibreSeparated_within (C : PolyPreprocess.Catalog d) {D : State n d} {P : Parameters C.apply D}
    (L : Layout P) (c : Coordinates P) (m) (W : Input n d) (t) (ok : allowed n d k m (W,D))
    (bound : ∀ x, (c.pin x).2 ≤ pinBound (extent C k n m))
    (dims : ∀ i, P.dim i ≤ extent C k n m) (pr : ∀ i, P.p i ≤ extent C k n m)
    (blocks : P.blocks ≤ extent C k n m) (cap : c.Bounded (extent C k n m) fuel)
    (width : ∀ i, L.width i ≤ extent C k n m) :
    Within (7*allowance C k n m) (fibreSeparated L c W k (extent C k n m) t) := by
  let b := allowance C k n m
  let u := extent C k n m
  have bill := instruction_le C k n m .components
  have pin : P.blocks*(u*u)*pinBound u ≤ b := by
    calc
      _ ≤ u*(u*u)*pinBound u := by gcongr
      _ = 10240*u^9 := by unfold pinBound; ring
      _ ≤ Kernel.weight*u^24 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (extent_pos ..) (by decide))
      _ ≤ b := by dsimp only [u,b,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega
  unfold fibreSeparated
  apply (Within.bind (regular_within C m W D ok) (c := 3*b) _).mono (by dsimp [b]; omega)
  intro E; split
  · constructor
  apply Within.spend (b := 2*b)
  · cases (rootSearch W D k).1 with
    | none =>
      apply Within.spend (b := b)
      · apply ((fibreRecover_bits c W t bound dims pr).bind (c := 0) _).mono (by omega)
        intro r; cases r <;> constructor
      · dsimp [b]; omega
    | some root =>
      have pos : 1 ≤ u := extent_pos ..
      have coef : P.blocks*(254*(u+1)^7) ≤ b := by
        calc
          _ ≤ u*(254*((2*u)^7)) := Nat.mul_le_mul blocks
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = 32512*u^8 := by ring
          _ ≤ Kernel.weight*u^24 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
          _ ≤ _ := by dsimp only [u,b,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega
      apply Within.spend (b := b)
      · exact ((fibreComponents_bits L c W root t cap dims pr width).bind (c := 0) (fun _ => Within.result _)).mono (by omega)
      · dsimp [b]; omega
  · have := root_le C m W D ok; dsimp [b]; omega

def fibreRound (L : Layout P) (c : Coordinates P) (qs : Input n d) (k width : Nat) : NetworkProgram n d (LinearStep P) := do
  let first := c.pin 0
  if ← charge first.2 (fun _ => request (qs,first.1)) then return .answer true
  if P.totalDim = 0 then return .answer false
  let I := pool w D qs
  let M ← charge (Kernel.crucial.schedule.bits width) fun _ => fibrePrune c width (I.card+1) I
  let W := network (M ∩ I)
  match ← translate c.prepareQuery (queryMissing P W) with
  | none => return .answer true
  | some t => fibreSeparated L c W k width t

theorem fibreRound_erase (L : Layout P) (c : Coordinates P) (qs : Input n d) (k width) :
    (fibreRound L c qs k width).erase = (round L qs).erase := by
  simp only [fibreRound,PolyMeter.round,erase_bind,erase_charge,c.pin_ok]
  congr 1; funext b; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · rfl
    simp only [erase_bind,erase_charge,fibrePrune_erase]
    congr 1; funext M
    rw [fibreMissing_erase]
    congr 1; funext t; cases t <;> first | rfl | apply fibreSeparated_erase
  · rfl

theorem fibreRound_within (C : PolyPreprocess.Catalog d) {D : State n d} {P : Parameters C.apply D}
    (L : Layout P) (c : Coordinates P) (qs : Input n d) (h : ArityBound k qs)
    (dim : P.totalDim ≤ extent C k n qs.length) (pr : ∀ i, P.p i ≤ extent C k n qs.length)
    (blocks : P.blocks ≤ extent C k n qs.length) (cap : c.Bounded (extent C k n qs.length) fuel)
    (width : ∀ i, L.width i ≤ extent C k n qs.length) (bound : ∀ x, (c.pin x).2 ≤ pinBound (extent C k n qs.length)) :
    Within (11*allowance C k n qs.length) (fibreRound L c qs k (extent C k n qs.length)) := by
  let b := allowance C k n qs.length
  let u := extent C k n qs.length
  let I := pool C.apply D qs
  have pos : 1 ≤ u := extent_pos ..
  have dims i := (Finset.single_le_sum (f := P.dim) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans dim
  have miss : (1+P.totalDim)*pinBound u ≤ b := by
    calc
      _ ≤ (2*u)*pinBound u := Nat.mul_le_mul_right _ (by change _ ≤ u at dim; omega)
      _ = 20480*u^7 := by unfold pinBound; ring
      _ ≤ Kernel.weight*u^24 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide))
      _ ≤ b := by dsimp only [u,b,extent,allowance,stageRate]; rw [mul_pow,← Nat.mul_assoc]; gcongr; omega
  have first := (bound 0).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 1+P.totalDim)).trans miss)
  unfold fibreRound
  apply (Within.bind (within_billed (fun _ => request (qs,(c.pin 0).1)) first (query_local _)) (c := 10*b) _).mono (by dsimp [b]; omega)
  intro hit; cases hit
  · simp only [Bool.false_eq_true, ↓reduceIte]; split
    · constructor
    have cost := fibrePool_allowance C qs h c dim bound
    apply (Within.bind (Within.spend (t := 2*b) cost (by have := instruction_le C k n qs.length .crucial; dsimp [b]; omega)) (c := 8*b) _).mono (by omega)
    intro M
    apply (Within.bind ((fibreMissing_bits c (network (M ∩ I)) bound).mono miss) (c := 7*b) _).mono (by omega)
    intro opt; cases opt with
    | none => constructor
    | some t => exact fibreSeparated_within C L c _ _ t (pool_allowed C.apply D h Finset.inter_subset_right D) bound dims pr blocks cap width
  · constructor

end ZhukCSP.PolyFieldTape
