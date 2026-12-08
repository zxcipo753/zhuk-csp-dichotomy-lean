import ZhukCSP.PrimWeakening
import ZhukCSP.PrimGraph
import ZhukCSP.PolyWeakerInstance
import ZhukCSP.PolyTemplateCatalog

namespace ZhukCSP.Stored
open PolyPreprocess Search

/-- All masks, residues and strict supersets are stored before an instance is supplied. -/
structure LocalCut (d : Nat) where
  kind : CutKind
  keep : Vector Bool d

def packCut (c : DomainCut (Fin d)) : LocalCut d :=
  ⟨c.kind, Vector.ofFn fun a => decide (a ∈ c.keep)⟩

structure FibreData (d : Nat) where
  cut : Option (LocalCut d)
  chart : ChartData d

def prepareFibre (C : PolyPreprocess.Catalog d) : LookupTree (Fin d) (FibreData d) :=
  LookupTree.prepare (List.finRange d) fun values =>
    let D := Finset.univ.filter (fun a => values a)
    ⟨(lookup C.cuts D).map packCut, (chartLookup C.charts D).getD []⟩

def readFibre (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) (v : Fin n) :=
  tree.run (fun a => atCell D (v,a))

theorem readFibre_spec (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (v : Fin n) :
    (readFibre (prepareFibre C) D v).1 =
      ⟨(lookup C.cuts (fibre (domainSet D) v)).map packCut, columnsAt C.charts (domainSet D) v⟩ := by
  have same : Finset.univ.filter (fun a => (atCell D (v,a)).1 = true) = fibre (domainSet D) v := by
    ext a; simp [fibre]
  unfold readFibre prepareFibre
  rw [LookupTree.run_prepare_full _ List.mem_finRange]
  simp only [same, columnsAt]

theorem readFibre_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (v : Fin n) :
    (readFibre (prepareFibre C) D v).2 ≤ 1+d*6 := by
  unfold readFibre prepareFibre
  apply (LookupTree.run_prepare_cost _ _ _ 2 (fun _ => Nat.le_refl 2)).trans
  simp

def applyCut (D : Board n d Bool) (v : Fin n) (cut : LocalCut d) :=
  board n d fun z => Prim.both (atCell D z) fun _ =>
    Prim.whenTrue (Prim.equal z.1 v) fun _ => Prim.read cut.keep z.2

theorem applyCut_spec (D : Board n d Bool) (v : Fin n) (c : DomainCut (Fin d)) :
    domainSet (applyCut D v (packCut c)).1 = side (domainSet D) ⟨v,c.keep,some c.kind⟩ true := by
  ext z
  rw [domain_mem, applyCut, at_board, side, Finset.mem_filter, domain_mem]
  simp only [Prim.both_spec,Prim.whenTrue_spec,Prim.equal_spec]
  change (_ ∧ (z.1 = v → (Vector.ofFn (fun a => decide (a ∈ c.keep))).get z.2 = true)) ↔ _
  rw [get_ofFn]
  by_cases e : z.1 = v <;> simp [e]

theorem applyCut_cost (D : Board n d Bool) (v : Fin n) (c : LocalCut d) :
    (applyCut D v c).2 ≤ boardBound n d 6 := by
  apply board_cost
  intro z
  exact (Prim.both_cost _ _).trans (Nat.add_le_add_left (Prim.whenTrue_cost _ _) 3)

/-- The tag equality connects physical arity addresses with their dependent tree entries. -/
structure WeakeningBook (d k : Nat) where
  trees : Vector ((i : Fin (k+1)) × WeakTree d i.val) (k+1)
  tag : ∀ i, (trees.get i).1 = i

def prepareWeakening (w : Op (Fin d) a) (k : Nat) : WeakeningBook d k where
  trees := Vector.ofFn (fun i => ⟨i,weakTree w i.val⟩)
  tag i := congrArg Sigma.fst (get_ofFn _ i)

def WeakeningBook.tree (B : WeakeningBook d k) (i : Fin (k+1)) : Prim (WeakTree d i.val) :=
  Prim.seqEq (Prim.readOperand B.trees i) fun entry e =>
    Prim.ret (cast (congrArg (fun j : Fin (k+1) => WeakTree d j.val) ((congrArg Sigma.fst e).trans (B.tag i))) entry.2)

theorem prepared_weakening_tree (w : Op (Fin d) a) (i : Fin (k+1)) :
    ((prepareWeakening w k).tree i).1 = weakTree w i.val := by
  let entry (j : Fin (k+1)) : (l : Fin (k+1)) × WeakTree d l.val := ⟨j,weakTree w j.val⟩
  have unpack (v : (l : Fin (k+1)) × WeakTree d l.val) (e : v = entry i) :
    cast (congrArg (fun j : Fin (k+1) => WeakTree d j.val) (congrArg Sigma.fst e)) v.2 = weakTree w i.val := by
    subst v; rfl
  exact unpack _ (get_ofFn entry i)

def WeakeningBook.run (B : WeakeningBook d k) (q : Constraint n d) (D : Board n d Bool)
    (h : q.arity ≤ k) : Prim (List (Constraint n d)) := do
  let tree ← B.tree ⟨q.arity,Nat.lt_succ_of_le h⟩
  weaken q D tree

theorem prepared_weakening_spec (w : Op (Fin d) a) (q : Constraint n d) (D : Board n d Bool)
    (h : q.arity ≤ k) :
    ((prepareWeakening w k).run q D h).1.map Constraint.table =
      PolyWeakening.alternatives w (domainSet D) q.table := by
  change (weaken q D (((prepareWeakening w k).tree ⟨q.arity,Nat.lt_succ_of_le h⟩).result)).result.map _ = _
  rw [prepared_weakening_tree]
  exact weaken_agrees q D w

/-- Copy an output list in front of a shared suffix, allocating one cell per entry. -/
def copyOnto (tail : List α) : List α → Prim (List α) :=
  Prim.listRec (fun _ => Prim.ret tail) fun x next => Prim.seq (next ()) (Prim.cons x)

theorem copyOnto_value (xs ys : List α) : (copyOnto ys xs).1 = xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem copyOnto_cost (xs ys : List α) : (copyOnto ys xs).2 ≤ 1+xs.length*3 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    change 1+((1+(copyOnto ys xs).steps)+1) ≤ _
    rw [List.length_cons,Nat.succ_mul]; omega

/-- Walk the input positions from right to left. A suffix is ready when the
next group of weakened constraints is copied in front of it. -/
def flattenBefore (f : Fin m → Prim (List α)) :
    (j : Nat) → j ≤ m → List α → Prim (List α) :=
  fun j hj suffix => Prim.down (ctx := fun l => (_ : l ≤ m) ×' List α) (out := fun _ => List α)
    (fun s => Prim.ret s.2) (fun l s prev => do
      let first ← Prim.call fun _ => f ⟨l,s.1⟩
      let withGroup ← copyOnto s.2 first
      prev ⟨Nat.le_of_succ_le s.1,withGroup⟩) j ⟨hj,suffix⟩

theorem flattenBefore_value (f : Fin m → Prim (List α)) (j) (h : j ≤ m) (tail : List α) :
    (flattenBefore f j h tail).1 =
      ((List.finRange m).take j).flatMap (fun i => (f i).1) ++ tail := by
  induction j generalizing tail with
  | zero => rfl
  | succ j ih =>
    have lt : j < (List.finRange m).length := by simpa using h
    rw [List.take_succ_eq_append_getElem lt, List.flatMap_append, List.flatMap_singleton,
      List.getElem_finRange, List.append_assoc]
    change (flattenBefore f j (Nat.le_of_succ_le h) (copyOnto tail (f ⟨j,h⟩).1).1).1 = _
    rw [ih,copyOnto_value]
    rw [show Fin.cast List.length_finRange (⟨j,lt⟩ : Fin (List.finRange m).length) = (⟨j,h⟩ : Fin m) from Fin.ext (Fin.val_cast ..)]

theorem flattenBefore_cost (f : Fin m → Prim (List α)) (j) (h : j ≤ m) (tail : List α)
    (B W : Nat) (hb : ∀ i, (f i).2 ≤ B) (hw : ∀ i, (f i).1.length ≤ W) :
    (flattenBefore f j h tail).2 ≤ 1+j*(B+(1+W*3)+4) := by
  induction j generalizing tail with
  | zero => simp [flattenBefore, Prim.down, Prim.ret]
  | succ j ih =>
    let row := f ⟨j,h⟩
    let suffix := copyOnto tail row.1
    have fr := hb ⟨j,h⟩
    have cp := (copyOnto_cost row.1 tail).trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3 (hw ⟨j,h⟩)) 1)
    change suffix.steps ≤ _ at cp
    have rest := ih (Nat.le_of_succ_le h) suffix.1
    change row.steps ≤ _ at fr
    change 1+(1+((1+row.steps)+(suffix.steps+(1+(flattenBefore f j _ suffix.1).steps)))) ≤ _
    rw [Nat.succ_mul]; omega

def weakAt (B : WeakeningBook d k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (i : Fin m) :=
  Prim.seqEq (Prim.read qs i) fun q h => B.run q D (h ▸ b i)

def weakenAll (B : WeakeningBook d k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :=
  flattenBefore (weakAt B qs D b) m (Nat.le_refl _) []

theorem weakenAll_value (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :
    (weakenAll (prepareWeakening w k) qs D b).1.map Constraint.table =
      PolyWeakening.every w (domainSet D) (network qs) := by
  unfold weakenAll PolyWeakening.every
  rw [flattenBefore_value]
  simp only [List.take_of_length_le (List.length_finRange.le),List.append_nil,List.map_flatMap]
  unfold network
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  exact prepared_weakening_spec w (qs.get i) D (b i)

theorem weakenAll_cost (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) :
    (weakenAll (prepareWeakening w k) qs D (fun i => (b i).1)).2 ≤
      1+m*((3+weakeningBound d k r)+(1+weakeningWidth d k*3)+4) := by
  apply flattenBefore_cost
  · intro i
    let q := qs.get i
    let idx : Fin (k+1) := ⟨q.arity,Nat.lt_succ_of_le (b i).1⟩
    change 1+(2+(weaken q D ((prepareWeakening w k).tree idx).1).steps) ≤ _
    rw [prepared_weakening_tree, ← Nat.add_assoc]
    exact Nat.add_le_add_left (weaken_bounded q D w (b i).1 (b i).2) 3
  · intro i
    let q := qs.get i
    let idx : Fin (k+1) := ⟨q.arity,Nat.lt_succ_of_le (b i).1⟩
    change (weaken q D ((prepareWeakening w k).tree idx).1).result.length ≤ _
    rw [prepared_weakening_tree]
    exact weaken_length q D w (b i).1

def pinValue (D : Board n d Bool) (z : Point n d) :=
  board n d fun x => Prim.both (atCell D x) fun _ =>
    Prim.whenTrue (Prim.equal x.1 z.1) (fun _ => Prim.equal x.2 z.2)

theorem pinValue_spec (D : Board n d Bool) (z : Point n d) :
    domainSet (pinValue D z).1 = PolyWeakening.pinAt (domainSet D) z := by
  ext x
  rw [domain_mem,pinValue,at_board,Prim.both_spec,Prim.whenTrue_spec,Prim.equal_spec,Prim.equal_spec,
    PolyWeakening.pinAt,Finset.mem_filter,domain_mem]
  tauto

theorem pinValue_cost (D : Board n d Bool) (z : Point n d) :
    (pinValue D z).2 ≤ boardBound n d 6 := by
  apply board_cost
  intro x
  exact (Prim.both_cost _ _).trans (Nat.add_le_add_left (Prim.whenTrue_cost _ _) 3)

def simultaneous (B : WeakeningBook d k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (child : List (Constraint n d) → Board n d Bool → Prim Bool) :=
  Prim.seq (weakenAll B qs D b) fun relaxed => board n d fun z =>
    Prim.both (atCell D z) fun _ => Prim.seq (pinValue D z) fun X => Prim.call fun _ => child relaxed X

theorem simultaneous_spec (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (sub : PolyIrreducibility.Subsolver n d)
    (child : List (Constraint n d) → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, (child Q X).1 = sub (Q.map Constraint.table) (domainSet X)) :
    domainSet (simultaneous (prepareWeakening w k) qs D b child).1 =
      PolyWeakening.checkEvery sub w (network qs) (domainSet D) := by
  let relaxed := (weakenAll (prepareWeakening w k) qs D b).1
  let call (z : Point n d) := Prim.both (atCell D z) fun _ =>
    Prim.seq (pinValue D z) fun X => Prim.call fun _ => child relaxed X
  change domainSet (board n d call).1 = _
  ext z
  rw [domain_mem,at_board,PolyWeakening.checkEvery,Finset.mem_filter,domain_mem]
  unfold call
  rw [Prim.both_spec]
  apply and_congr_right
  intro _
  change (child relaxed (pinValue D z).1).1 = true ↔ _
  rw [ok,pinValue_spec,show relaxed.map Constraint.table = _ from weakenAll_value w qs D b]

theorem simultaneous_cost (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) (child : List (Constraint n d) → Board n d Bool → Prim Bool)
    (B : Nat) (hb : ∀ Q X, (child Q X).2 ≤ B) :
    (simultaneous (prepareWeakening w k) qs D (fun i => (b i).1) child).2 ≤
      (1+m*((3+weakeningBound d k r)+(1+weakeningWidth d k*3)+4))+
        boardBound n d (3+(boardBound n d 6+(1+B))) := by
  apply Nat.add_le_add (weakenAll_cost w qs D b)
  apply board_cost
  intro z
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  exact Nat.add_le_add (pinValue_cost _ _) (Nat.add_le_add_left (hb _ _) 1)

end ZhukCSP.Stored
