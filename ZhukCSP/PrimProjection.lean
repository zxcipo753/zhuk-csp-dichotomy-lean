import ZhukCSP.PrimGraph
import ZhukCSP.PrimLookupTree
import ZhukCSP.PolyIrreducibilityPass

namespace ZhukCSP.Stored

def keepVar (R : PairBoard n d) (D : Board n d Bool) (u v : Fin n) : Prim Bool :=
  Prim.seq (Prim.equal u v) fun same => Prim.branch same (fun _ => Prim.ret true) fun _ =>
    Prim.every d fun a => Prim.whenTrue (atCell D (u,a)) fun _ =>
      Prim.someIndex d fun b => Prim.both (atCell D (v,b)) fun _ => flipped (pairAt R (u,a) (v,b))

theorem keepVar_spec (R : PairBoard n d) (D : Board n d Bool) (u v : Fin n) :
    (keepVar R D u v).1 = PolyProjection.keep (pairSet R) (domainSet D) u v := by
  apply Bool.eq_iff_iff.mpr
  rw [PolyProjection.keep, decide_eq_true_iff]
  by_cases same : u = v
  · subst v; simp [keepVar,Prim.equal,Prim.seq,Prim.branch,Prim.ret]
  · have eqn : (Prim.equal u v).1 = false := Bool.eq_false_iff.mpr (fun h => same ((Prim.equal_spec ..).mp h))
    change (Prim.branch (Prim.equal u v).1 _ _).1 = true ↔ _
    rw [eqn, or_iff_right same]
    change (Prim.every d _).1 = true ↔ _
    simp only [Prim.every_spec, Prim.whenTrue_spec, Prim.someIndex_spec, Prim.both_spec, flipped_spec, domain_mem, pairSet_mem]

def rootMask (R : PairBoard n d) (D : Board n d Bool) (u : Fin n) :=
  Prim.tabulate n (keepVar R D u)

def pinMask (R : PairBoard n d) (mask : Vector Bool n) (u : Fin n) (a : Fin d) :=
  board n d fun z => Prim.seq (Prim.read mask z.1) fun keep =>
    Prim.branch keep (fun _ => pairAt R (u,a) z) (fun _ => Prim.equal z.2 a)

theorem pinMask_spec (R : PairBoard n d) (D : Board n d Bool) (u : Fin n) (a : Fin d) :
    domainSet (pinMask R (rootMask R D u).1 u a).1 = PolyProjection.queryDom (pairSet R) (domainSet D) u a := by
  ext z
  rw [domain_mem, pinMask, at_board, PolyProjection.queryDom, Finset.mem_filter]
  change (Prim.branch ((Prim.tabulate n _).1.get z.1) _ _).1 = true ↔ _
  rw [Prim.tabulate_get, keepVar_spec]
  cases PolyProjection.keep (pairSet R) (domainSet D) u z.1 <;>
    simp [Prim.branch, Prim.equal_spec]

/-- A leaf contains the surviving columns in their original order, including
each occurrence of repeated variables. -/
structure ProjectionShape (h : Nat) where
  size : Nat
  cols : Vector (Fin h) size

def shapeOf (p : Fin h → Bool) : ProjectionShape h :=
  let cols := (List.finRange h).filter p
  ⟨cols.length,Vector.ofFn cols.get⟩

def shapeTree (h : Nat) := LookupTree.prepare (List.finRange h) (@shapeOf h)

def selectColumns (tree : LookupTree (Fin h) (ProjectionShape h)) (scope : Vector (Fin n) h)
    (keep : Vector Bool n) := tree.run fun i => Prim.seq (Prim.read scope i) (Prim.read keep)

theorem selectColumns_spec (scope : Vector (Fin n) h) (keep : Vector Bool n) :
    (selectColumns (shapeTree h) scope keep).1 = shapeOf (fun i => keep.get (scope.get i)) :=
  LookupTree.run_prepare_full _ List.mem_finRange _ _

def gather (cols : Vector (Fin h) k) (v : Vector α h) : Prim (Vector α k) :=
  Prim.tabulate k fun j => Prim.seq (Prim.read cols j) (Prim.read v)

theorem gather_get (cols : Vector (Fin h) k) (v : Vector α h) (j : Fin k) :
    (gather cols v).1.get j = v.get (cols.get j) := Prim.tabulate_get .. 

theorem gather_cost (cols : Vector (Fin h) k) (v : Vector α h) : (gather cols v).2 ≤ 2+k*7 :=
  Prim.tabulate_cost _ 2 (fun _ => Nat.le_refl 2)

def gatherLive (q : Constraint n d) (D : Board n d Bool) (cols : Vector (Fin q.arity) k) :
    List (Vector (Fin d) q.arity) → Prim (List (Vector (Fin d) k)) :=
  Prim.listRec (fun _ => Prim.ret []) fun t next => do
    let live ← q.valid D t
    Prim.branch live (fun _ => do
      let row ← gather cols t
      let tail ← next ()
      Prim.cons row tail) next

theorem gatherLive_spec (q : Constraint n d) (D : Board n d Bool) (cols : Vector (Fin q.arity) k)
    (ts : List (Vector (Fin d) q.arity)) (y : Vector (Fin d) k) :
    y ∈ (gatherLive q D cols ts).1 ↔ ∃ t ∈ ts, (q.valid D t).1 = true ∧ y = (gather cols t).1 := by
  induction ts with
  | nil => simp [gatherLive, Prim.listRec, Prim.ret]
  | cons t ts ih =>
    change y ∈ (Prim.branch (q.valid D t).1 _ _).1 ↔ _
    cases l : (q.valid D t).1 with
    | true =>
      change y ∈ (gather cols t).1 :: (gatherLive q D cols ts).1 ↔ _
      rw [List.exists_mem_cons_iff, List.mem_cons, ih]
      simp [l]
    | false =>
      change y ∈ (gatherLive q D cols ts).1 ↔ _
      rw [List.exists_mem_cons_iff, ih]
      simp [l]

def projectUsing (q : Constraint n d) (D : Board n d Bool) (s : ProjectionShape q.arity) :=
  Prim.seq (gather s.cols q.scope) fun scope =>
    Prim.seq (gatherLive q D s.cols q.tuples) fun ts => Prim.ret (⟨s.size,scope,ts⟩ : Constraint n d)

def projectRow {q : Constraint n d} (tree : LookupTree (Fin q.arity) (ProjectionShape q.arity)) (D : Board n d Bool)
    (keep : Vector Bool n) : Prim (Constraint n d) :=
  Prim.seq (selectColumns tree q.scope keep) (projectUsing q D)

private theorem projectedRows (q : Constraint n d) (D : Board n d Bool) (cs : List (Fin q.arity)) :
    (((gatherLive q D (Vector.ofFn cs.get) q.tuples).1.map Vector.get).toFinset) =
      (q.table.rows.filter (q.table.Valid (domainSet D))).image (fun t => t ∘ cs.get) := by
  have coord (t : Vector (Fin d) q.arity) : (gather (Vector.ofFn cs.get) t).1.get = t.get ∘ cs.get :=
    funext fun j => by rw [gather_get, get_ofFn]; rfl
  have right (tab : Table (Fin n) (Fin d)) (cols : List (Fin tab.arity)) (y : Tuple (Fin d) cols.length) :
      y ∈ (tab.rows.filter (tab.Valid (domainSet D))).image (fun t => t ∘ cols.get) ↔
        ∃ t, tab.Valid (domainSet D) t ∧ t ∘ cols.get = y := by
    simp only [Finset.mem_image,Finset.mem_filter]
    exact ⟨fun ⟨t,⟨_,h⟩,e⟩ => ⟨t,h,e⟩,fun ⟨t,h,e⟩ => ⟨t,⟨h.1,h⟩,e⟩⟩
  ext y
  refine Iff.trans ?_ (right q.table cs y).symm
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨t,ht,hl,rfl⟩ := (gatherLive_spec ..).mp hs
    exact ⟨t.get,(q.valid_spec D t ht).mp hl,(coord t).symm⟩
  · rintro ⟨t,live,rfl⟩
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp live.1)
    subst t
    exact ⟨_,(gatherLive_spec ..).mpr ⟨v,hv,(q.valid_spec D v hv).mpr live,rfl⟩,
      coord v⟩

theorem projectRow_spec (q : Constraint n d) (D : Board n d Bool) (keep : Vector Bool n) :
    (projectRow (q := q) (shapeTree q.arity) D keep).1.table =
      PolyProjection.project q.table (domainSet D) keep.get := by
  let p (i : Fin q.arity) := keep.get (q.scope.get i)
  let cs := (List.finRange q.arity).filter p
  change (projectUsing q D (selectColumns _ q.scope keep).1).1.table = _
  rw [selectColumns_spec]
  have scope : (gather (Vector.ofFn cs.get) q.scope).1.get = (q.scope.get ∘ cs.get) :=
    funext fun j => by rw [gather_get,get_ofFn]; rfl
  exact congrArg₂ (Table.mk cs.length) scope (projectedRows q D cs)

theorem gatherLive_length (q : Constraint n d) (D : Board n d Bool) (cols : Vector (Fin q.arity) k)
    (ts : List (Vector (Fin d) q.arity)) : (gatherLive q D cols ts).1.length ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons t ts ih =>
    change List.length (α := Vector (Fin d) k) (Prim.branch (q.valid D t).1 _ _).1 ≤ ts.length+1
    cases (q.valid D t).1 with
    | true => exact Nat.succ_le_succ ih
    | false => exact Nat.le_succ_of_le ih

theorem gatherLive_cost (q : Constraint n d) (D : Board n d Bool) (cols : Vector (Fin q.arity) k)
    (ts : List (Vector (Fin d) q.arity)) :
    (gatherLive q D cols ts).2 ≤ 1+ts.length*(validBound q.arity+(2+k*7)+4) := by
  induction ts with
  | nil => simp [gatherLive, Prim.listRec, Prim.ret]
  | cons t ts ih =>
    have cur := q.valid_cost D t
    have g := gather_cost cols t
    change 1+((q.valid D t).steps+(Prim.branch (q.valid D t).1 _ _).steps) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    cases (q.valid D t).1 with
    | false =>
      change 1+((q.valid D t).steps+(1+(1+(gatherLive q D cols ts).steps))) ≤ _
      omega
    | true =>
      change 1+((q.valid D t).steps+(1+((gather cols t).steps+((1+(gatherLive q D cols ts).steps)+1)))) ≤ _
      omega

def projectBound (k r : Nat) := (1+k*6)+(2+k*7)+(1+r*(validBound k+(2+k*7)+4))

theorem projectRow_cost (q : Constraint n d) (D : Board n d Bool) (keep : Vector Bool n) :
    (projectRow (q := q) (shapeTree q.arity) D keep).2 ≤ projectBound q.arity q.tuples.length := by
  let sel := selectColumns (shapeTree q.arity) q.scope keep
  let s := sel.1
  have cost : sel.steps ≤ 1+q.arity*6 := by
    apply (LookupTree.run_prepare_cost _ _ _ 2 (fun _ => Nat.le_refl 2)).trans
    simp
  have ks : s.size ≤ q.arity := by
    change (selectColumns _ q.scope keep).1.size ≤ _
    rw [selectColumns_spec]
    apply (List.length_filter_le ..).trans_eq List.length_finRange
  have g := gather_cost s.cols q.scope
  have rows := gatherLive_cost q D s.cols q.tuples
  change sel.steps+((gather s.cols q.scope).steps+((gatherLive q D s.cols q.tuples).steps+0)) ≤ _
  unfold projectBound
  apply (Nat.add_le_add cost (Nat.add_le_add g (Nat.add_le_add_right rows 0))).trans
  simp only [Nat.add_zero, Nat.add_assoc]
  gcongr

abbrev ShapeTree (h : Nat) := LookupTree (Fin h) (ProjectionShape h)

structure ProjectionBook (k : Nat) where
  trees : Vector ((i : Fin (k+1)) × ShapeTree i.val) (k+1)
  tag : ∀ i, (trees.get i).1 = i

def projectionBook (k : Nat) : ProjectionBook k where
  trees := Vector.ofFn fun i => ⟨i,shapeTree i.val⟩
  tag i := congrArg Sigma.fst (get_ofFn _ i)

def ProjectionBook.tree (B : ProjectionBook k) (i : Fin (k+1)) : Prim (ShapeTree i.val) :=
  Prim.seqEq (Prim.readOperand B.trees i) fun e h => Prim.ret
    (cast (congrArg (fun j : Fin (k+1) => ShapeTree j.val) ((congrArg Sigma.fst h).trans (B.tag i))) e.2)

theorem projectionBook_tree (i : Fin (k+1)) : ((projectionBook k).tree i).1 = shapeTree i.val := by
  let entry (j : Fin (k+1)) : (l : Fin (k+1)) × ShapeTree l.val := ⟨j,shapeTree j.val⟩
  have unpack (v : (l : Fin (k+1)) × ShapeTree l.val) (e : v = entry i) :
    cast (congrArg (fun j : Fin (k+1) => ShapeTree j.val) (congrArg Sigma.fst e)) v.2 = shapeTree i.val := by
    subst v; rfl
  exact unpack _ (get_ofFn entry i)

def projectAt (B : ProjectionBook k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (mask : Vector Bool n) (i : Fin m) : Prim (Constraint n d) :=
  Prim.seqEq (Prim.read qs i) fun q h => do
    let tree ← B.tree ⟨q.arity,Nat.lt_succ_of_le (h ▸ b i)⟩
    projectRow (q := q) tree D mask

def projectedRowsAt (B : ProjectionBook k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (mask : Vector Bool n) :=
  Prim.tabulate m (projectAt B qs D b mask)

theorem projectedNetwork (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (mask : Vector Bool n) :
    network (projectedRowsAt (projectionBook k) qs D b mask).1 =
      (network qs).map (fun q => PolyProjection.project q (domainSet D) mask.get) := by
  unfold network projectedRowsAt
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  rw [Prim.tabulate_get]
  change (projectRow (q := qs.get i) ((projectionBook k).tree ⟨(qs.get i).arity,Nat.lt_succ_of_le (b i)⟩).1 D mask).1.table = _
  rw [projectionBook_tree]
  exact projectRow_spec _ _ _

theorem projectedRowsAt_bounded (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) (mask : Vector Bool n) :
    Bounded (projectedRowsAt (projectionBook k) qs D (fun i => (b i).1) mask).1 k r := by
  intro i
  let within (q : Constraint n d) := q.arity ≤ k ∧ q.tuples.length ≤ r
  change within ((Prim.tabulate m _).1.get i)
  rw [Prim.tabulate_get]
  let q := qs.get i
  change (projectRow (q := q) ((projectionBook k).tree ⟨q.arity,Nat.lt_succ_of_le (b i).1⟩).1 D mask).1.arity ≤ k ∧
    (projectRow (q := q) ((projectionBook k).tree ⟨q.arity,Nat.lt_succ_of_le (b i).1⟩).1 D mask).1.tuples.length ≤ r
  rw [projectionBook_tree]
  let shape := (selectColumns (shapeTree q.arity) q.scope mask).1
  change shape.size ≤ k ∧ (gatherLive q D shape.cols q.tuples).1.length ≤ r
  refine ⟨?_,(gatherLive_length ..).trans (b i).2⟩
  unfold shape
  rw [selectColumns_spec]
  exact ((List.length_filter_le ..).trans_eq List.length_finRange).trans (b i).1

def projectionQuery (B : ProjectionBook k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (R : PairBoard n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool) (z : Point n d) :=
  Prim.both (atCell D z) fun _ => do
    let mask ← rootMask R D z.1
    let input ← projectedRowsAt B qs D b mask
    let dom ← pinMask R mask z.1 z.2
    Prim.call fun _ => child input dom

def filterProjections (B : ProjectionBook k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool) : Prim (Board n d Bool) := do
  let seeds ← seed qs D
  let R ← closePairs seeds
  board n d (projectionQuery B qs D b R child)

theorem seed_network (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    pairSet (seed qs D).1 = pairSeed (listNetwork (network qs)) (domainSet D) := by
  rw [seed_spec]
  unfold pairSeed
  apply Finset.filter_congr
  intro z _
  unfold PairAllowed
  apply and_congr_right
  intro _
  let cond (q : Table (Fin n) (Fin d)) :=
    ∀ i j, q.scope i = z.1.1 → q.scope j = z.2.1 →
      ∃ t, q.Valid (domainSet D) t ∧ t i = z.1.2 ∧ t j = z.2.2
  change (∀ i, cond ((qs.get i).table)) ↔ (∀ j, cond (listNetwork (network qs) j))
  classical
  have e := exists_row qs (fun q => ¬ cond q)
  exact ⟨fun h j => by_contra fun bad => (e.mpr ⟨j,bad⟩).elim (fun i no => no (h i)),
    fun h i => by_contra fun bad => (e.mp ⟨i,bad⟩).elim (fun j no => no (h j))⟩

set_option maxHeartbeats 800000 in
theorem filterProjections_spec_on (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ mask X, let Q := (projectedRowsAt (projectionBook k) qs D b mask).1
      (child Q X).1 = sub (network Q) (domainSet X)) :
    domainSet (filterProjections (projectionBook k) qs D b child).1 =
      PolyIrreducibility.filterPins sub (network qs) (domainSet D) := by
  let R := (closePairs (seed qs D).1).1
  have pairEq : pairSet R = PolyProjection.pairs (network qs) (domainSet D) := by
    rw [show pairSet R = _ from closePairs_spec (seed qs D).1, seed_network]; rfl
  ext z
  rw [domain_mem, PolyIrreducibility.filterPins, Finset.mem_filter, domain_mem]
  change (atCell (board n d (projectionQuery (projectionBook k) qs D b R child)).result z).1 = true ↔ _
  rw [at_board,projectionQuery,Prim.both_spec]
  apply and_congr_right
  intro _
  let mask := (rootMask R D z.1).1
  change (child (projectedRowsAt _ qs D b mask).1 (pinMask R mask z.1 z.2).1).1 = true ↔ _
  rw [ok, projectedNetwork, show domainSet (pinMask R mask z.1 z.2).1 = _ from pinMask_spec R D z.1 z.2, pairEq]
  have eqn : mask.get = PolyProjection.keep (pairSet R) (domainSet D) z.1 :=
    funext fun v => (Prim.tabulate_get _ v).trans (keepVar_spec R D z.1 v)
  rw [eqn,pairEq]

theorem filterProjections_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (sub : PolyIrreducibility.Subsolver n d)
    (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (ok : ∀ Q X, (child Q X).1 = sub (network Q) (domainSet X)) :
    domainSet (filterProjections (projectionBook k) qs D b child).1 =
      PolyIrreducibility.filterPins sub (network qs) (domainSet D) :=
  filterProjections_spec_on qs D b sub child (fun _ X => ok _ X)

def keepBound (d : Nat) := 2+(1+d*(3+(2+d*(8+6))+5))

theorem keepVar_cost (R : PairBoard n d) (D : Board n d Bool) (u v : Fin n) :
    (keepVar R D u v).2 ≤ keepBound d := by
  change 1+(Prim.branch (Prim.equal u v).1 _ _).steps ≤ _
  cases (Prim.equal u v).1 with
  | true => unfold keepBound; change 1+(1+0) ≤ _; omega
  | false =>
    change 1+(1+(Prim.every d _).steps) ≤ _
    rw [← Nat.add_assoc]
    apply Nat.add_le_add_left
    apply Prim.every_cost
    intro a
    apply (Prim.whenTrue_cost _ _).trans
    apply Nat.add_le_add_left
    apply Prim.someIndex_cost
    exact fun _ => Prim.both_cost ..

theorem projectedRowsAt_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) (mask : Vector Bool n) :
    (projectedRowsAt (projectionBook k) qs D (fun i => (b i).1) mask).2 ≤
      2+m*(3+projectBound k r+5) := by
  apply Prim.tabulate_cost
  intro i
  change 1+(2+(projectRow (q := qs.get i) ((projectionBook k).tree ⟨(qs.get i).arity,Nat.lt_succ_of_le (b i).1⟩).1 D mask).steps) ≤ _
  rw [projectionBook_tree]
  have h := projectRow_cost (qs.get i) D mask
  obtain ⟨hk,hr⟩ := b i
  have mono : projectBound (qs.get i).arity (qs.get i).tuples.length ≤ projectBound k r := by
    unfold projectBound validBound
    gcongr
  change 1+(2+(projectRow (q := qs.get i) (shapeTree (qs.get i).arity) D mask).steps) ≤ _
  omega

def projectionBound (n m d k r child : Nat) :=
  boardBound n d (boardBound n d (12+m*(checkBound k r+6))) +
    ((3+(n*d)*(n*d)*(tightenBound n d+4)) +
    boardBound n d (3+((2+n*(keepBound d+5))+((2+m*(3+projectBound k r+5))+(boardBound n d 6+(1+child))))))

theorem filterProjections_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) (child : Vector (Constraint n d) m → Board n d Bool → Prim Bool)
    (B : Nat) (hc : ∀ Q X, (child Q X).2 ≤ B) :
    (filterProjections (projectionBook k) qs D (fun i => (b i).1) child).2 ≤ projectionBound n m d k r B := by
  apply Nat.add_le_add (seed_cost _ _ b)
  apply Nat.add_le_add (closePairs_cost _)
  apply board_cost
  intro z
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add_left
  apply Nat.add_le_add (Prim.tabulate_cost _ _ (keepVar_cost _ _ _))
  apply Nat.add_le_add (projectedRowsAt_cost qs D b _)
  apply Nat.add_le_add _ (Nat.add_le_add_left (hc _ _) 1)
  apply board_cost
  intro y
  let R := (closePairs (seed qs D).1).1
  let mask := (rootMask R D z.1).1
  change 1+(Prim.branch (mask.get y.1) (fun _ => pairAt R z y) (fun _ => Prim.equal y.2 z.2)).steps ≤ 6
  cases mask.get y.1 with
  | true => exact Nat.le_refl 6
  | false => change 3 ≤ 6; decide

theorem projection_polynomial {f : Nat → Nat → Nat} (d k r : Nat) (h : PolyBound f) :
    PolyBound (fun n m => projectionBound n m d k r (f n m)) := by
  unfold projectionBound tightenBound boardBound
  repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | exact h | apply bound_add | apply bound_mul

end ZhukCSP.Stored
