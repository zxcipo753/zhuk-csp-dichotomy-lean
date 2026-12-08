import ZhukCSP.PrimDomainTests
import ZhukCSP.PrimBacksub
import ZhukCSP.PolyCoordinateSweep

namespace ZhukCSP.StoredGaussian

open Gaussian PolyCoordinate

def constantPoint (n : Nat) (a : α) := Prim.tabulate n (fun _ => Prim.ret a)

theorem constantPoint_get (n : Nat) (a : α) : (constantPoint n a).1.get = fun _ => a :=
  funext (Prim.tabulate_get _)

theorem constantPoint_cost (n : Nat) (a : α) : (constantPoint n a).2 ≤ 2+n*5 :=
  Prim.tabulate_cost _ 0 (fun _ => Nat.le_refl 0)

def zeroDigit (p : Nat) : Scalar p := ⟨0,Nat.zero_lt_succ p⟩

def unitPoint (p : Nat) (j : Fin n) : Prim (Vector (Scalar p) n) :=
  Prim.tabulate n fun i => Prim.seq (Prim.equal i j) fun same =>
    Prim.branch same (fun _ => Prim.ret (1 : Fin (p+1))) (fun _ => Prim.ret (0 : Fin (p+1)))

theorem unitPoint_get [_root_.Fact (p+1).Prime] (j : Fin n) :
    (unitPoint p j).1.get = Pi.single j 1 := by
  funext i
  rw [unitPoint,Prim.tabulate_get]
  change (Prim.branch (Prim.equal i j).1 _ _).1 = _
  by_cases e : i = j
  · subst i; rw [(Prim.equal_spec ..).mpr rfl,Pi.single_eq_same]; rfl
  · rw [Bool.eq_false_iff.mpr (fun y => e ((Prim.equal_spec ..).mp y)),Pi.single_eq_of_ne e]; rfl

theorem unitPoint_cost (p : Nat) (j : Fin n) : (unitPoint p j).2 ≤ 2+n*7 := by
  apply Prim.tabulate_cost _ 2
  intro i
  change 1+(Prim.branch (Prim.equal i j).1 _ _).steps ≤ 2
  cases (Prim.equal i j).1 <;> exact Nat.le_refl 2

def probesInBlock (p n : Nat) := do
  let ix ← Stored.indices n
  let units ← Prim.mapList (unitPoint p) ix
  let zero ← constantPoint n (zeroDigit p)
  Prim.cons zero units

theorem probesInBlock_value [_root_.Fact (p+1).Prime] (n : Nat) :
    (probesInBlock p n).1.map Vector.get = (0 : Tuple (Scalar p) n) :: (List.finRange n).map (fun i => Pi.single i 1) := by
  change (constantPoint n _).1.get :: ((Prim.mapList _ (Stored.indices n).1).1.map Vector.get) = _
  rw [constantPoint_get,Prim.mapList_result,Stored.indices_value,List.map_map]
  exact congrArg (List.cons _) (List.map_congr_left (fun i _ => unitPoint_get i))

theorem probesInBlock_length (p n : Nat) : (probesInBlock p n).1.length = n+1 := by
  change ((Prim.mapList _ (Stored.indices n).1).1).length+1 = _
  rw [Prim.mapList_result,List.length_map,Stored.indices_value,List.length_finRange]

def probeBuildBound (n : Nat) := (1+n*9)+(1+n*((2+n*7)+4))+(2+n*5)+1

theorem probesInBlock_cost (p n : Nat) : (probesInBlock p n).2 ≤ probeBuildBound n := by
  have a := Stored.indices_cost n
  have b := Prim.mapList_cost (unitPoint p) (Stored.indices n).1 _ (unitPoint_cost p)
  rw [Stored.indices_value,List.length_finRange] at b
  have c := constantPoint_cost n (zeroDigit p)
  change (Stored.indices n).steps+((Prim.mapList _ (Stored.indices n).1).steps+((constantPoint n _).steps+1)) ≤ _
  rw [Stored.indices_value]
  unfold probeBuildBound
  omega

abbrev MaskedQuery (p n : Nat) := Vector Bool n → Vector (Scalar p) n → Prim Bool

def selected (mask : Vector Bool n) := Finset.univ.filter (fun i => mask.get i)

def selectIndex (mask : Vector Bool n) (j : Fin n) := Prim.tabulate n fun i =>
  Prim.seq (Prim.equal i j) fun same => Prim.branch same (fun _ => Prim.ret true) (fun _ => Prim.read mask i)

theorem selectIndex_set (mask : Vector Bool n) (j : Fin n) :
    selected (selectIndex mask j).1 = insert j (selected mask) := by
  ext i
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  rw [selectIndex,Prim.tabulate_get]
  change (Prim.branch (Prim.equal i j).1 _ _).1 = true ↔ _
  by_cases h : i = j
  · rw [(Prim.equal_spec ..).mpr h]; simp [Prim.branch,Prim.ret,h]
  · rw [Bool.eq_false_iff.mpr (fun y => h ((Prim.equal_spec ..).mp y))]
    exact (or_iff_right h).symm

theorem selectIndex_cost (mask : Vector Bool n) (j : Fin n) : (selectIndex mask j).2 ≤ 2+n*8 := by
  apply Prim.tabulate_cost _ 3
  intro i
  change 1+(Prim.branch (Prim.equal i j).1 _ _).steps ≤ 3
  cases (Prim.equal i j).1 <;> exact of_decide_eq_true rfl

def findBlockMiss (points : List (Vector (Scalar p) n)) (test : Vector (Scalar p) n → Prim Bool) :=
  Stored.findStored (fun x => Prim.seq (test x) Prim.negate) points

theorem findBlockMiss_value [_root_.Fact (p+1).Prime] (test : Vector (Scalar p) n → Prim Bool)
    (pred : Points (p+1) n → Bool) (agree : ∀ x, (test x).1 = pred x.get) :
    (findBlockMiss (probesInBlock p n).1 test).1.map Vector.get = missAt pred := by
  rw [findBlockMiss,Stored.findStored_result,missAt,← probesInBlock_value,List.find?_map]
  congr 2
  funext x
  exact congrArg (!·) (agree x)

structure MaskSweep (p n : Nat) where
  free : Vector Bool n
  rows : List (Row (Scalar p) n)

def MaskSweep.model (s : MaskSweep p n) : Sweep (p+1) n := ⟨selected s.free,s.rows⟩

def scanCoordinate (F : FieldBook p) (points : List (Vector (Scalar p) n)) (query : MaskedQuery p n)
    (s : MaskSweep p n) (j : Fin n) : Prim (MaskSweep p n) := do
  let mask ← selectIndex s.free j
  let miss ← findBlockMiss points (query mask)
  let _ ← Prim.tag
  match miss with
  | none => return ⟨mask,s.rows⟩
  | some t =>
    let r ← recoverRow F (query mask) t
    let rows ← Prim.cons r s.rows
    return ⟨s.free,rows⟩

theorem scanCoordinate_value [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (query : MaskedQuery p n) (oracle : Oracle (p+1) n)
    (agree : ∀ mask x, (query mask x).1 = oracle (selected mask) x.get) (s : MaskSweep p n) (j : Fin n) :
    (scanCoordinate F (probesInBlock p n).1 query s j).1.model = advance oracle s.model j := by
  let mask := (selectIndex s.free j).1
  let test := oracle (insert j (selected s.free))
  have same (x) : (query mask x).1 = test x.get := (agree mask x).trans (congrArg (fun I => oracle I x.get) (selectIndex_set ..))
  let miss := (findBlockMiss (probesInBlock p n).1 (query mask)).1
  have h : miss.map Vector.get = missAt test := findBlockMiss_value _ _ same
  have ref : advance oracle s.model j = (match missAt test with
    | none => ⟨insert j (selected s.free),s.rows⟩
    | some t => ⟨selected s.free,recoverEquation (p+1) test t :: s.rows⟩) := by
      unfold advance
      dsimp only [MaskSweep.model]
      cases missAt test <;> rfl
  rw [ref,← h]
  change (match miss with
    | none => Prim.ret (⟨mask,s.rows⟩ : MaskSweep p n)
    | some t => Prim.seq (recoverRow F (query mask) t) fun r =>
      Prim.seq (Prim.cons r s.rows) fun rows => Prim.ret ⟨s.free,rows⟩).1.model = _
  cases miss with
  | none => exact congrArg (fun I => Sweep.mk I s.rows) (selectIndex_set ..)
  | some t =>
    exact congrArg (fun r => Sweep.mk (selected s.free) (r :: s.rows)) (recoverRow_value ok _ test same t)

def scanBound (p n B : Nat) := (2+n*8)+(1+(n+1)*((B+1)+4))+1+recoveryBound p n B+1

theorem scanCoordinate_cost (F : FieldBook p) (query : MaskedQuery p n) (B : Nat)
    (hb : ∀ mask x, (query mask x).2 ≤ B) (s : MaskSweep p n) (j : Fin n) :
    (scanCoordinate F (probesInBlock p n).1 query s j).2 ≤ scanBound p n B := by
  let mask := (selectIndex s.free j).1
  let points := (probesInBlock p n).1
  let miss := findBlockMiss points (query mask)
  have a := selectIndex_cost s.free j
  have b : miss.steps ≤ 1+(n+1)*((B+1)+4) := by
    rw [← probesInBlock_length p n]
    exact Stored.findStored_cost _ _ _ (fun x => Nat.add_le_add_right (hb mask x) 1)
  change (selectIndex s.free j).steps+(miss.steps+(1+(match miss.1 with
    | none => Prim.ret (⟨mask,s.rows⟩ : MaskSweep p n)
    | some t => Prim.seq (recoverRow F (query mask) t) fun r =>
      Prim.seq (Prim.cons r s.rows) fun rows => Prim.ret ⟨s.free,rows⟩).steps)) ≤ _
  unfold scanBound
  cases miss.1 with
  | none => change _+(miss.steps+(1+0)) ≤ _; omega
  | some t =>
    have c := recoverRow_cost F (query mask) B (hb mask) t
    change _+(miss.steps+(1+((recoverRow F (query mask) t).steps+(1+0)))) ≤ _
    omega

/-- Scan indices in increasing order, retaining a stored independent set
of coordinates and one equation for each dependent coordinate. -/
def foldCoordinates (advance : MaskSweep p n → Fin n → Prim (MaskSweep p n)) (s : MaskSweep p n) :
    (j : Nat) → j ≤ n → Prim (MaskSweep p n) :=
  Prim.down (ctx := fun j => j ≤ n) (out := fun _ => MaskSweep p n) (fun _ => Prim.ret s)
    (fun j h prev => Prim.seq (prev (Nat.le_of_succ_le h)) fun t => Prim.call fun _ => advance t ⟨j,h⟩)

theorem foldCoordinates_value (step : MaskSweep p n → Fin n → Prim (MaskSweep p n))
    (act : Sweep (p+1) n → Fin n → Sweep (p+1) n) (ok : ∀ s i, (step s i).1.model = act s.model i)
    (s : MaskSweep p n) (j) (h : j ≤ n) :
    (foldCoordinates step s j h).1.model = ((List.finRange n).take j).foldl act s.model := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < (List.finRange n).length := by simpa using h
    rw [List.take_succ_eq_append_getElem lt,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,List.getElem_finRange]
    rw [show Fin.cast List.length_finRange (⟨j,lt⟩ : Fin (List.finRange n).length) = (⟨j,h⟩ : Fin n) from Fin.ext rfl]
    exact (ok _ _).trans (congrArg (fun z => act z ⟨j,h⟩) (ih (Nat.le_of_succ_le h)))

theorem foldCoordinates_cost (step : MaskSweep p n → Fin n → Prim (MaskSweep p n))
    (B : Nat) (bound : ∀ s i, (step s i).2 ≤ B) (s : MaskSweep p n) (j) (h : j ≤ n) :
    (foldCoordinates step s j h).2 ≤ 1+j*(B+4) := by
  induction j with
  | zero => simp [foldCoordinates,Prim.down,Prim.ret]
  | succ j ih =>
    let rest := foldCoordinates step s j (Nat.le_of_succ_le h)
    have a : rest.steps ≤ 1+j*(B+4) := ih _
    have b := bound rest.1 ⟨j,h⟩
    change 1+(1+((1+rest.steps)+(1+(step rest.1 ⟨j,h⟩).steps))) ≤ _
    rw [Nat.succ_mul]; omega

def learnRows (F : FieldBook p) (query : MaskedQuery p n) : Prim (Option (List (Row (Scalar p) n))) := do
  let mask ← constantPoint n false
  let zero ← constantPoint n (zeroDigit p)
  let yes ← Prim.call fun _ => query mask zero
  Prim.branch yes (fun _ => do
    let points ← probesInBlock p n
    let s ← foldCoordinates (scanCoordinate F points query) ⟨mask,[]⟩ n (Nat.le_refl _)
    return some s.rows) (fun _ => Prim.ret none)

theorem learnRows_value [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (query : MaskedQuery p n) (oracle : Oracle (p+1) n)
    (agree : ∀ mask x, (query mask x).1 = oracle (selected mask) x.get) :
    (learnRows F query).1 = learnAll oracle := by
  let mask := (constantPoint n false).1
  let zero := (constantPoint n (zeroDigit p)).1
  have m : selected mask = ∅ := by ext i; simp [selected,mask,constantPoint_get]
  have z : zero.get = 0 := constantPoint_get .. 
  have hit := agree mask zero
  rw [m,z] at hit
  change (Prim.branch (query mask zero).1 _ _).1 = _
  rw [hit,learnAll]
  cases oracle ∅ 0 with
  | false => rfl
  | true =>
    let s : MaskSweep p n := ⟨mask,[]⟩
    have init : s.model = ⟨∅,[]⟩ := congrArg (fun I => Sweep.mk I []) m
    have all := foldCoordinates_value _ _ (scanCoordinate_value ok query oracle agree) s n (Nat.le_refl _)
    rw [List.take_of_length_le List.length_finRange.le,init] at all
    exact congrArg (fun t => some t.rows) all

def learnRowsBound (p n B : Nat) := 2*(2+n*5)+(1+B)+1+probeBuildBound n+(1+n*(scanBound p n B+4))

theorem learnRows_cost (F : FieldBook p) (query : MaskedQuery p n) (B : Nat)
    (hb : ∀ mask x, (query mask x).2 ≤ B) : (learnRows F query).2 ≤ learnRowsBound p n B := by
  let mask := (constantPoint n false).1
  let zero := (constantPoint n (zeroDigit p)).1
  let s : MaskSweep p n := ⟨mask,[]⟩
  let step := scanCoordinate F (probesInBlock p n).1 query
  have m := constantPoint_cost n false
  have z := constantPoint_cost n (zeroDigit p)
  have call := hb mask zero
  have pr := probesInBlock_cost p n
  have fold := foldCoordinates_cost step (scanBound p n B) (scanCoordinate_cost F query B hb) s n (Nat.le_refl _)
  change (constantPoint n false).steps+((constantPoint n (zeroDigit p)).steps+((1+(query mask zero).steps)+(Prim.branch (query mask zero).1 _ _).steps)) ≤ _
  unfold learnRowsBound
  cases (query mask zero).1 with
  | false => change _+(_+((1+_)+(1+0))) ≤ _; omega
  | true => change _+(_+((1+_)+(1+((probesInBlock p n).steps+((foldCoordinates step s n _).steps+0))))) ≤ _; omega

theorem learnRows_count (F : FieldBook p) (query : MaskedQuery p n) {rs}
    (hit : (learnRows F query).1 = some rs) : rs.length ≤ n := by
  let mask := (constantPoint n false).1
  let zero := (constantPoint n (zeroDigit p)).1
  let points := (probesInBlock p n).1
  let init : MaskSweep p n := ⟨mask,[]⟩
  let step := scanCoordinate F points query
  have one s j : (step s j).1.rows.length ≤ s.rows.length+1 := by
    let test := query (selectIndex s.free j).1
    change (match (findBlockMiss points test).1 with
      | none => Prim.ret (MaskSweep.mk (selectIndex s.free j).1 s.rows)
      | some t => Prim.seq (recoverRow F test t) (fun r => Prim.seq (Prim.cons r s.rows) (fun rows => Prim.ret ⟨s.free,rows⟩))).1.rows.length ≤ _
    cases (findBlockMiss points test).1 with
    | none => exact Nat.le_succ _
    | some t => exact Nat.le_refl _
  have count (j : Nat) (h : j ≤ n) : (foldCoordinates step init j h).1.rows.length ≤ j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (one (foldCoordinates step init j (Nat.le_of_succ_le h)).1 ⟨j,h⟩).trans (Nat.succ_le_succ (ih _))
  change (Prim.branch (query mask zero).1 _ _).1 = some rs at hit
  cases what : (query mask zero).1 with
  | false => rw [what] at hit; contradiction
  | true =>
    rw [what] at hit
    have eqn : (foldCoordinates step init n (Nat.le_refl _)).1.rows = rs := Option.some.inj hit
    rw [← eqn]; exact count n _

end ZhukCSP.StoredGaussian
