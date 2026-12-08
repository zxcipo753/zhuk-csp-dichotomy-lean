import ZhukCSP.PrimProductSlice
import ZhukCSP.M5RestrictionBridge

namespace ZhukCSP.Stored

open Search PolyCoordinate PolyIrreducibility StoredGaussian

variable {b : Nat} {ps : Vector Nat b}

namespace Crucial

/-- The mask indexes constraint occurrences. Removing an entry copies the
mask once and preserves the indices of every other occurrence. -/
def without (A : Vector Bool N) (i : Fin N) :=
  Prim.tabulate N fun j => Prim.seq (Prim.equal j i) fun same =>
    Prim.branch same (fun _ => Prim.ret false) (fun _ => Prim.read A j)

theorem without_set (A : Vector Bool N) (i : Fin N) :
    selected (without A i).1 = (selected A).erase i := by
  ext j
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  rw [without,Prim.tabulate_get]
  change (Prim.branch (Prim.equal j i).1 _ _).1 = true ↔ _
  by_cases e : j = i
  · rw [(Prim.equal_spec ..).mpr e]; simp [Prim.branch,Prim.ret,e]
  · rw [Bool.eq_false_iff.mpr (fun y => e ((Prim.equal_spec ..).mp y))]
    exact (and_iff_right e).symm

theorem without_cost (A : Vector Bool N) (i : Fin N) : (without A i).2 ≤ 2+N*8 := by
  apply Prim.tabulate_cost _ 3
  intro j
  change 1+(Prim.branch (Prim.equal j i).1 _ _).steps ≤ 3
  cases (Prim.equal j i).1 <;> exact of_decide_eq_true rfl

abbrev Stronger (N : Nat) := Fin N → Fin N → Prim Bool

def minimal (less : Stronger N) (A : Vector Bool N) (i : Fin N) :=
  Prim.every N fun j => Prim.whenTrue (Prim.read A j) fun _ => flipped (less j i)

theorem minimal_spec (less : Stronger N) (A : Vector Bool N) (i : Fin N) :
    (minimal less A i).1 = true ↔ ∀ j ∈ selected A, (less j i).1 ≠ true := by
  rw [minimal,Prim.every_spec]
  simp only [Prim.whenTrue_spec,flipped_spec,selected,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem minimal_cost (less : Stronger N) (B : Nat) (h : ∀ i j, (less i j).2 ≤ B) (A : Vector Bool N) (i : Fin N) :
    (minimal less A i).2 ≤ 1+N*((2+(B+1))+5) := by
  apply Prim.every_cost
  intro j
  exact (Prim.whenTrue_cost _ _).trans (Nat.add_le_add_left (Nat.add_le_add_right (h j i) 1) 2)

def removable (less : Stronger N) (full : Vector Bool N → Prim Bool) (A : Vector Bool N) (i : Fin N) :=
  Prim.both (Prim.read A i) fun _ => Prim.both (minimal less A i) fun _ =>
    Prim.seq (without A i) fun B => flipped (full B)

theorem removable_spec (less : Stronger N) (full : Vector Bool N → Prim Bool) (A : Vector Bool N) (i : Fin N) :
    (removable less full A i).1 = true ↔ i ∈ selected A ∧ (minimal less A i).1 = true ∧
      (full (without A i).1).1 = false := by
  rw [removable,Prim.both_spec,Prim.both_spec]
  simp only [selected,Finset.mem_filter,Finset.mem_univ,true_and]
  change (_ ∧ _ ∧ (flipped _).1 = true) ↔ _
  rw [flipped_spec,Bool.not_eq_true]
  rfl

def removableBound (N B F : Nat) := 2+((1+N*((2+(B+1))+5))+1+((2+N*8)+(F+1)))

theorem removable_cost (less : Stronger N) (full : Vector Bool N → Prim Bool) (B F : Nat)
    (hb : ∀ i j, (less i j).2 ≤ B) (hf : ∀ A, (full A).2 ≤ F) (A : Vector Bool N) (i : Fin N) :
    (removable less full A i).2 ≤ removableBound N B F :=
  (Prim.both_cost _ _).trans (Nat.add_le_add_left ((Prim.both_cost _ _).trans
    (Nat.add_le_add (Nat.add_le_add_right (minimal_cost less B hb A i) 1)
      (Nat.add_le_add (without_cost A i) (Nat.add_le_add_right (hf _) 1)))) 2)

def prune (order : List (Fin N)) (less : Stronger N) (full : Vector Bool N → Prim Bool) :
    Nat → Vector Bool N → Prim (Vector Bool N) :=
  Prim.down (ctx := fun _ => Vector Bool N) (out := fun _ => Vector Bool N) Prim.ret
    (fun _ A prev => do
      let candidate ← findStored (removable less full A) order
      let _ ← Prim.tag
      match candidate with
      | none => return A
      | some i => Prim.seq (without A i) prev)

theorem prune_step (order : List (Fin N)) (less : Stronger N) (full : Vector Bool N → Prim Bool)
    (fuel : Nat) (A : Vector Bool N) : (prune order less full (fuel+1) A).1 =
      match order.find? (fun i => (removable less full A i).1) with
      | none => A
      | some i => (prune order less full fuel (without A i).1).1 := by
  rw [← findStored_result]
  change (match (findStored _ order).1 with
    | none => Prim.ret A
    | some i => Prim.seq (without A i) fun E => Prim.call fun _ => prune order less full fuel E).1 = _
  cases (findStored (removable less full A) order).1 <;> rfl

def Upward (less : Stronger N) (A : Vector Bool N) : Prop :=
  ∀ i ∈ selected A, ∀ j, (less i j).1 = true → j ∈ selected A

theorem prune_spec (order : List (Fin N)) (complete : ∀ i, i ∈ order) (less : Stronger N)
    (full : Vector Bool N → Prim Bool) (fuel : Nat) (A : Vector Bool N)
    (room : (selected A).card < fuel) (miss : (full A).1 = false) (up : Upward less A) :
    let final := (prune order less full fuel A).1
    selected final ⊆ selected A ∧ (full final).1 = false ∧ Upward less final ∧
      ∀ i ∈ selected final, (minimal less final i).1 = true → (full (without final i).1).1 = true := by
  induction fuel generalizing A with
  | zero => omega
  | succ fuel ih =>
    dsimp only
    rw [prune_step]
    cases pick : order.find? (fun i => (removable less full A i).1) with
    | none =>
      refine ⟨Finset.Subset.refl _,miss,up,fun i hi hm => ?_⟩
      have none := List.find?_eq_none.mp pick i (complete i)
      cases hit : (full (without A i).1).1 with
      | true => rfl
      | false => exact (none ((removable_spec ..).mpr ⟨hi,hm,hit⟩)).elim
    | some i =>
      obtain ⟨mem,minimalHere,bad⟩ := (removable_spec less full A i).mp (List.find?_some (p := fun j => (removable less full A j).1) pick)
      let next := (without A i).1
      have sub : selected next ⊆ selected A := (without_set A i) ▸ Finset.erase_subset i (selected A)
      have dec : (selected next).card < fuel := by
        rw [show selected next = _ from without_set A i,Finset.card_erase_of_mem mem]
        have pos := Finset.card_pos.mpr ⟨i,mem⟩
        omega
      have closed : Upward less next := by
        intro j hj k stricter
        rw [show selected next = _ from without_set A i,Finset.mem_erase]
        refine ⟨?_,up j (sub hj) k stricter⟩
        rintro rfl
        exact (minimal_spec ..).mp minimalHere j (sub hj) stricter
      obtain ⟨le,no,kept,terminal⟩ := ih next dec bad closed
      exact ⟨le.trans sub,no,kept,terminal⟩

def pruneBound (N B F : Nat) := (1+N*(removableBound N B F+4))+(2+N*8)+4

theorem prune_cost (order : List (Fin N)) (length : order.length ≤ N) (less : Stronger N)
    (full : Vector Bool N → Prim Bool) (B F : Nat) (hb : ∀ i j, (less i j).2 ≤ B)
    (hf : ∀ A, (full A).2 ≤ F) (fuel : Nat) (A : Vector Bool N) :
    (prune order less full fuel A).2 ≤ 1+fuel*pruneBound N B F := by
  induction fuel generalizing A with
  | zero => simp [prune,Prim.down,Prim.ret]
  | succ fuel ih =>
    let find := findStored (removable less full A) order
    have scan : find.steps ≤ 1+N*(removableBound N B F+4) :=
      (findStored_cost _ _ _ (removable_cost less full B F hb hf A)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ length) 1)
    change 1+(1+(find.steps+(1+(match find.1 with
      | none => Prim.ret A
      | some i => Prim.seq (without A i) fun E => Prim.call fun _ => prune order less full fuel E).steps))) ≤ _
    rw [Nat.succ_mul]
    cases find.1 with
    | none => change 1+(1+(find.steps+(1+0))) ≤ _; unfold pruneBound; omega
    | some i =>
      have erase := without_cost A i
      have cont := ih (without A i).1
      change 1+(1+(find.steps+(1+((without A i).steps+(1+(prune order less full fuel (without A i).1).steps))))) ≤ _
      unfold pruneBound at *; omega

abbrev Tuples (d h : Nat) := List (Vector (Fin d) h)

def relation (ts : Tuples d h) : Finset (Tuple (Fin d) h) := (ts.map Vector.get).toFinset

theorem in_relation (ts : Tuples d h) (v : Vector (Fin d) h) : v.get ∈ relation ts ↔ v ∈ ts := by
  rw [relation,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨u,mem,eqn⟩
    have same : u = v := Vector.ext fun i hi => congrFun eqn ⟨i,hi⟩
    exact same ▸ mem
  · intro mem; exact ⟨v,mem,rfl⟩

def subsetRows (xs ys : Tuples d h) :=
  flipped (Prim.anyList (fun x => flipped (Prim.anyList (tupleEq x) ys)) xs)

theorem subsetRows_spec (xs ys : Tuples d h) :
    (subsetRows xs ys).1 = true ↔ relation xs ⊆ relation ys := by
  simp only [subsetRows,flipped_spec,Prim.anyList_spec,not_exists,not_and]
  classical
  constructor
  · intro all t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    apply (in_relation ys v).mpr
    by_contra no
    exact (all v hv) (fun u hu e => no ((tupleEq_spec v u).mp e ▸ hu))
  · intro sub v hv no
    exact no v ((in_relation ys v).mp (sub ((in_relation xs v).mpr hv))) ((tupleEq_spec v v).mpr rfl)

def subsetBound (k r : Nat) := (1+r*(((1+r*((2+k*8)+4))+1)+4))+1

theorem subsetRows_cost (xs ys : Tuples d h) (hk : h ≤ k) (hx : xs.length ≤ r) (hy : ys.length ≤ r) :
    (subsetRows xs ys).2 ≤ subsetBound k r := by
  have one (x : Vector (Fin d) h) : (Prim.anyList (tupleEq x) ys).2 ≤ 1+r*((2+k*8)+4) :=
    (Prim.anyList_cost _ _ _ (tupleEq_cost x)).trans (by gcongr)
  have a := Prim.anyList_cost (fun x => flipped (Prim.anyList (tupleEq x) ys)) xs _ (fun x => Nat.add_le_add_right (one x) 1)
  unfold subsetBound
  exact Nat.add_le_add_right (a.trans (by gcongr)) 1

/-- The source occurrence determines the arity and scope of every candidate. -/
structure PoolRow (rows : Vector (Constraint n d) m) where
  origin : Fin m
  tuples : Tuples d (rows.get origin).arity

def PoolRow.materialize {rows : Vector (Constraint n d) m} (u : PoolRow rows) : Prim (Constraint n d) :=
  Prim.seqEq (Prim.read rows u.origin) fun q eqn =>
    Prim.ret {q with tuples := cast (congrArg (fun c : Constraint n d => Tuples d c.arity) eqn.symm) u.tuples}

def PoolRow.stronger {rows : Vector (Constraint n d) m} (u v : PoolRow rows) :=
  Prim.seqEq (Prim.equal u.origin v.origin) fun same tag => Prim.seq Prim.tag fun _ =>
    if h : same = true then
      let eqn := (Prim.equal_spec u.origin v.origin).mp (tag ▸ h)
      let xs := cast (congrArg (fun i => Tuples d (rows.get i).arity) eqn) u.tuples
      Prim.both (subsetRows xs v.tuples) fun _ => flipped (subsetRows v.tuples xs)
    else Prim.ret false

theorem PoolRow.stronger_spec {rows : Vector (Constraint n d) m} (u v : PoolRow rows) :
    (u.stronger v).1 = true ↔ ∃ e : u.origin = v.origin,
      relation (cast (congrArg (fun i => Tuples d (rows.get i).arity) e) u.tuples) ⊂ relation v.tuples := by
  unfold PoolRow.stronger
  change Prim.result (if h : (Prim.equal u.origin v.origin).1 = true then _ else _) = true ↔ _
  by_cases e : u.origin = v.origin
  · rw [dite_eq_left ((Prim.equal_spec ..).mpr e),Prim.both_spec,flipped_spec,subsetRows_spec,subsetRows_spec]
    exact ⟨fun h => ⟨e,h⟩,fun ⟨_,h⟩ => h⟩
  · rw [dite_eq_right (fun h => e ((Prim.equal_spec ..).mp h))]
    exact ⟨Bool.noConfusion,fun ⟨eqn,_⟩ => (e eqn).elim⟩

theorem PoolRow.stronger_cost {rows : Vector (Constraint n d) m} (u v : PoolRow rows)
    (bound : ∀ i, (rows.get i).arity ≤ k) (hu : u.tuples.length ≤ r) (hv : v.tuples.length ≤ r) :
    (u.stronger v).2 ≤ 2+((subsetBound k r+1)+(subsetBound k r+1)) := by
  obtain ⟨i,xs⟩ := u
  obtain ⟨j,ys⟩ := v
  by_cases e : i = j
  · subst j
    change 1+(1+Prim.steps (α := Bool) (if h : (Prim.equal i i).1 = true then _ else _)) ≤ _
    rw [dite_eq_left ((Prim.equal_spec ..).mpr rfl)]
    have cost := (Prim.both_cost (subsetRows xs ys) (fun _ => flipped (subsetRows ys xs))).trans
      (Nat.add_le_add (Nat.add_le_add_right (subsetRows_cost xs ys (bound i) hu hv) 1)
        (Nat.add_le_add_right (subsetRows_cost ys xs (bound i) hv hu) 1))
    change 1+(1+((subsetRows xs ys).both (fun _ => flipped (subsetRows ys xs))).steps) ≤ _
    omega
  · change 1+(1+Prim.steps (α := Bool) (if h : (Prim.equal i j).1 = true then _ else _)) ≤ _
    rw [dite_eq_right (fun h => e ((Prim.equal_spec ..).mp h))]
    change 2 ≤ _; omega

def localChoices (book : WeakeningBook d k) (q : Constraint n d) (D : Board n d Bool) (h : q.arity ≤ k) :=
  Prim.seq (book.tree ⟨q.arity,Nat.lt_succ_of_le h⟩) fun tree => do
    let strict ← tree.run (localTest q D)
    let base ← filterStored (q.valid D) q.tuples
    Prim.cons base strict

theorem localChoices_value (w : Op (Fin d) a) (q : Constraint n d) (D : Board n d Bool) (h : q.arity ≤ k) :
    (localChoices (prepareWeakening w k) q D h).1.map relation =
      q.table.rows.filter (q.table.Valid (domainSet D)) :: PolyWeakening.ordered (PolyWeakening.supersets w (domainSet D) q.table) := by
  let idx : Fin (k+1) := ⟨q.arity,Nat.lt_succ_of_le h⟩
  change relation (filterStored (q.valid D) q.tuples).1 ::
    ((((prepareWeakening w k).tree idx).1.run (localTest q D)).1.map relation) = _
  rw [prepared_weakening_tree,show ((weakTree w q.arity).run _).1.map relation = _ from weakTree_relations q D w]
  apply congrArg (fun U => U :: _)
  rw [filterStored_value]
  have accept (t : Tuple (Fin d) q.table.arity) := @Finset.mem_filter _ (q.table.Valid (domainSet D)) (fun _ => inferInstance) q.table.rows t
  apply Finset.ext
  intro t
  constructor
  · intro owned
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp owned)
    obtain ⟨mem,live⟩ := List.mem_filter.mp mv
    have ok := (q.valid_spec D v mem).mp live
    exact (accept v.get).mpr ⟨ok.1,ok⟩
  · intro accepted
    obtain ⟨mem,ok⟩ := (accept t).mp accepted
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hv,(q.valid_spec D v hv).mpr ok⟩,rfl⟩)

theorem localChoices_length (w : Op (Fin d) a) (q : Constraint n d) (D : Board n d Bool) (h : q.arity ≤ k) :
    (localChoices (prepareWeakening w k) q D h).1.length ≤ weakeningWidth d k+1 := by
  have eqn := congrArg List.length (localChoices_value w q D h)
  have size {α : Type} [Encodable α] (S : Finset α) : (PolyWeakening.ordered S).length = S.card := by
    unfold PolyWeakening.ordered
    exact Finset.length_sort _
  change (List.map relation _).length = (PolyWeakening.ordered (PolyWeakening.supersets w (domainSet D) q.table)).length+1 at eqn
  rw [List.length_map,size] at eqn
  rw [eqn]
  apply Nat.add_le_add_right
  exact (PolyWeakening.alternatives_bound w (domainSet D) q.table).trans (Nat.pow_le_pow_right (by decide)
    ((Nat.pow_le_pow_left (Nat.le_succ d) q.arity).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h)))

def localChoicesBound (d k r : Nat) := 2+weakeningBound d k r+(1+r*(validBound k+5))+1

theorem localChoices_cost (w : Op (Fin d) a) (q : Constraint n d) (D : Board n d Bool)
    (h : q.arity ≤ k) (hr : q.tuples.length ≤ r) :
    (localChoices (prepareWeakening w k) q D h).2 ≤ localChoicesBound d k r := by
  let tree := weakTree w q.arity
  let strict := tree.run (localTest q D)
  have lookup : strict.steps ≤ weakeningBound d k r := weakTree_run_cost q D w h hr
  have filter := filterStored_cost (q.valid D) q.tuples (validBound q.arity) (q.valid_cost D)
  have price : validBound q.arity ≤ validBound k := by unfold validBound; gcongr
  let idx : Fin (k+1) := ⟨q.arity,Nat.lt_succ_of_le h⟩
  change 2+(((((prepareWeakening w k).tree idx).1).run (localTest q D)).steps+((filterStored (q.valid D) q.tuples).steps+1)) ≤ _
  rw [prepared_weakening_tree]
  have orig := filter.trans (show _ ≤ 1+r*(validBound k+5) by gcongr)
  change 2+(strict.steps+((filterStored (q.valid D) q.tuples).steps+1)) ≤ _
  unfold localChoicesBound; omega

def atOriginIndex (book : WeakeningBook d k) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (h : ∀ i, (rows.get i).arity ≤ k) (i : Fin m) :=
  Prim.seqEq (Prim.read rows i) fun q eqn =>
    Prim.seq (localChoices book q D (eqn ▸ h i)) fun ts =>
      Prim.mapList (fun v => Prim.ret (⟨i,cast (congrArg (fun c : Constraint n d => Tuples d c.arity) eqn) v⟩ : PoolRow rows)) ts

def makePool (book : WeakeningBook d k) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (h : ∀ i, (rows.get i).arity ≤ k) :=
  Prim.seq (flattenBefore (atOriginIndex book rows D h) m (Nat.le_refl _) []) packList

theorem poolList (book : WeakeningBook d k) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (h : ∀ i, (rows.get i).arity ≤ k) :
    (makePool book rows D h).1.data.toList =
      (List.finRange m).flatMap (fun i => (localChoices book (rows.get i) D (h i)).1.map (PoolRow.mk i)) := by
  change (packList _).1.data.toList = _
  rw [packList_value,flattenBefore_value]
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil]
  apply List.flatMap_congr
  intro i _
  exact Prim.mapList_result (fun v => Prim.ret (PoolRow.mk i v)) _

theorem pool_count (w : Op (Fin d) a) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (h : ∀ i, (rows.get i).arity ≤ k) :
    (makePool (prepareWeakening w k) rows D h).1.count ≤ m*(weakeningWidth d k+1) := by
  let chunk i := (localChoices (prepareWeakening w k) (rows.get i) D (h i)).1.map (PoolRow.mk (rows := rows) i)
  have sum (xs : List (Fin m)) : (xs.flatMap chunk).length ≤ xs.length*(weakeningWidth d k+1) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih =>
      have one : (chunk i).length ≤ weakeningWidth d k+1 := by
        unfold chunk; rw [List.length_map]; exact localChoices_length w (rows.get i) D (h i)
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add one ih
  have eqn := congrArg List.length (poolList (prepareWeakening w k) rows D h)
  rw [Vector.length_toList] at eqn
  rw [eqn]
  simpa only [chunk,List.length_finRange] using sum (List.finRange m)

def poolBound (m d k r : Nat) :=
  1+m*((1+localChoicesBound d k r+(1+(weakeningWidth d k+1)*4))+(1+(weakeningWidth d k+1)*3)+4)+
    (2+(m*(weakeningWidth d k+1))*4)

theorem pool_cost (w : Op (Fin d) a) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (cap : Bounded rows k r) :
    (makePool (prepareWeakening w k) rows D (fun i => (cap i).1)).2 ≤ poolBound m d k r := by
  let book := prepareWeakening w k
  let h i := (cap i).1
  let group := atOriginIndex book rows D h
  have len i : (group i).1.length ≤ weakeningWidth d k+1 := by
    change (Prim.mapList (fun v => Prim.ret (PoolRow.mk (rows := rows) i v)) (localChoices book (rows.get i) D (h i)).1).1.length ≤ _
    rw [Prim.mapList_result,List.length_map]
    exact localChoices_length w (rows.get i) D (h i)
  have price i : (group i).steps ≤ 1+localChoicesBound d k r+(1+(weakeningWidth d k+1)*4) := by
    let choices := localChoices book (rows.get i) D (h i)
    let tag (v : Tuples d (rows.get i).arity) := Prim.ret (PoolRow.mk (rows := rows) i v)
    have copied := Prim.mapList_cost tag choices.1 0 (fun _ => Nat.le_refl 0)
    have count := localChoices_length w (rows.get i) D (h i)
    change choices.1.length ≤ _ at count
    have c := localChoices_cost w (rows.get i) D (h i) (cap i).2
    change choices.steps ≤ _ at c
    change 1+(choices.steps+(Prim.mapList tag choices.1).steps) ≤ _
    exact (Nat.add_le_add_left (Nat.add_le_add c (copied.trans (by gcongr))) 1).trans_eq (Nat.add_assoc ..).symm
  let raw := flattenBefore group m (Nat.le_refl _) []
  have flat := flattenBefore_cost group m (Nat.le_refl _) [] _ _ price len
  have count : raw.1.length ≤ m*(weakeningWidth d k+1) := by
    have eqn := congrArg List.length (packList_value raw.1)
    rw [Vector.length_toList] at eqn
    rw [← eqn]; exact pool_count w rows D h
  exact Nat.add_le_add flat ((packList_cost _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 2))

def strongerAt {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N) : Stronger N :=
  fun i j => do
    let left ← Prim.read pool i
    let right ← Prim.read pool j
    left.stronger right

def keep (less : Stronger N) (on : Vector Bool N) (i : Fin N) :=
  Prim.both (Prim.read on i) fun _ => minimal less on i

def getRow {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N) (i : Fin N) :=
  Prim.seq (Prim.read pool i) PoolRow.materialize

/-- Select the strongest surviving relations from each occurrence and pack their
tables and original scopes for an actual lower-rank call. -/
def frontier {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (on : Vector Bool N) := do
  let kept ← filterStored (keep (strongerAt pool) on) order
  let qs ← Prim.mapList (getRow pool) kept
  packList qs

theorem frontier_value {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (on : Vector Bool N) :
    (frontier pool order on).1.data.toList =
      (order.filter (fun i => (keep (strongerAt pool) on i).1)).map (fun i => (pool.get i).materialize.1) := by
  change (packList _).1.data.toList = _
  rw [packList_value,Prim.mapList_result,filterStored_value]
  rfl

theorem frontier_count {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (on : Vector Bool N) : (frontier pool order on).1.count ≤ order.length := by
  have eqn := congrArg List.length (frontier_value pool order on)
  rw [Vector.length_toList,List.length_map] at eqn
  rw [eqn]
  exact List.length_filter_le ..

theorem localChoices_tuples (w : Op (Fin d) a) (q : Constraint n d) (D : Board n d Bool)
    (h : q.arity ≤ k) (hr : q.tuples.length ≤ r) {ts}
    (mem : ts ∈ (localChoices (prepareWeakening w k) q D h).1) : ts.length ≤ max r ((d+1)^k) := by
  let idx : Fin (k+1) := ⟨q.arity,Nat.lt_succ_of_le h⟩
  change ts ∈ (filterStored (q.valid D) q.tuples).1 ::
    (((prepareWeakening w k).tree idx).1.run (localTest q D)).1 at mem
  rcases List.mem_cons.mp mem with e | hit
  · rw [e,filterStored_value]
    exact (List.length_filter_le ..).trans (hr.trans (le_max_left ..))
  · rw [prepared_weakening_tree] at hit
    have present : {q with tuples := ts} ∈ (weaken q D (weakTree w q.arity)).1 := by
      change _ ∈ (Prim.mapList _ _).1
      rw [Prim.mapList_result]
      exact List.mem_map.mpr ⟨ts,hit,rfl⟩
    exact (weaken_output_bound q D w h present).2.trans (le_max_right ..)

theorem pool_tuples (w : Op (Fin d) a) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (cap : Bounded rows k r) :
    let V := (makePool (prepareWeakening w k) rows D (fun i => (cap i).1)).1
    ∀ i, (V.data.get i).tuples.length ≤ max r ((d+1)^k) := by
  intro V i
  have mem : V.data.get i ∈ V.data.toList :=
    List.mem_iff_get.mpr ⟨⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩,rfl⟩
  change _ ∈ (makePool _ _ _ _).1.data.toList at mem
  rw [poolList] at mem
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨ts,h,eqn⟩ := List.mem_map.mp hit
  rw [← eqn]
  exact localChoices_tuples w (rows.get j) D (cap j).1 (cap j).2 h

theorem frontier_bounded {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (on : Vector Bool N) (h : ∀ i, (rows.get i).arity ≤ k)
    (sizes : ∀ i, (pool.get i).tuples.length ≤ r) : Bounded (frontier pool order on).1.data k r := by
  let V := (frontier pool order on).1
  intro i
  have mem : V.data.get i ∈ V.data.toList :=
    List.mem_iff_get.mpr ⟨⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩,rfl⟩
  change _ ∈ (frontier pool order on).1.data.toList at mem
  rw [frontier_value] at mem
  obtain ⟨j,_,eqn⟩ := List.mem_map.mp mem
  change (V.data.get i).arity ≤ k ∧ (V.data.get i).tuples.length ≤ r
  rw [← eqn]
  exact ⟨h _,sizes j⟩

def comparisonBound (k r : Nat) := 2+(2+((subsetBound k r+1)+(subsetBound k r+1)))

theorem strongerAt_cost {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (h : ∀ i, (rows.get i).arity ≤ k) (sizes : ∀ i, (pool.get i).tuples.length ≤ r) (i j : Fin N) :
    (strongerAt pool i j).2 ≤ comparisonBound k r := by
  have p := (pool.get i).stronger_cost (pool.get j) h (sizes i) (sizes j)
  change 1+(1+((pool.get i).stronger (pool.get j)).steps) ≤ _
  unfold comparisonBound; omega

def frontierBound (N B : Nat) := (1+N*((2+(1+N*((2+(B+1))+5)))+5))+(1+N*6)+(2+N*4)

theorem frontier_cost {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (len : order.length ≤ N) (on : Vector Bool N) (B : Nat)
    (bound : ∀ i j, (strongerAt pool i j).2 ≤ B) :
    (frontier pool order on).2 ≤ frontierBound N B := by
  let test := keep (strongerAt pool) on
  let kept := filterStored test order
  have keepCost i : (test i).2 ≤ 2+(1+N*((2+(B+1))+5)) :=
    (Prim.both_cost _ _).trans (Nat.add_le_add_left (minimal_cost _ B bound on i) 2)
  have size : kept.1.length ≤ N := by
    change (filterStored _ _).1.length ≤ N
    rw [filterStored_value]; exact (List.length_filter_le ..).trans len
  have filtering := (filterStored_cost test order _ keepCost).trans
    (show _ ≤ 1+N*((2+(1+N*((2+(B+1))+5)))+5) by gcongr)
  let out := Prim.mapList (getRow pool) kept.1
  have copying := (Prim.mapList_cost (getRow pool) kept.1 2 (fun _ => Nat.le_refl 2)).trans
    (show _ ≤ 1+N*6 by gcongr)
  have sizeOut : out.1.length ≤ N := by
    change (Prim.mapList _ _).1.length ≤ N
    rw [Prim.mapList_result,List.length_map]; exact size
  have packing := (packList_cost out.1).trans (Nat.add_le_add_left (Nat.mul_le_mul_right 4 sizeOut) 2)
  change kept.steps ≤ _ at filtering
  change out.steps ≤ _ at copying
  change kept.steps+(out.steps+(packList out.1).steps) ≤ _
  unfold frontierBound; omega

/-- Probe the current affine slice on the physical frontier returned by the mask. -/
def covers (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (pool : Vector (PoolRow q.rows) N) (order : List (Fin N))
    (points : List (ProductPoint ps.get width.get)) (on : Vector Bool N) := do
  let W ← frontier pool order on
  let miss ← parameterMiss points (C.test F H child ⟨W.count,W.data,q.dom⟩)
  let _ ← Prim.tag
  return miss.isNone

theorem covers_spec [∀ i, _root_.Fact (ps.get i+1).Prime]
    (C : MixedChart n d ps) (F : ProductFields ps.get) (exactF : ∀ i, (F.field i).1.Exact)
    {width : Vector Nat b} (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (pool : Vector (PoolRow q.rows) N) (order : List (Fin N))
    (points : List (ProductPoint ps.get width.get)) (on : Vector Bool N)
    (correct : ∀ x, let W := (frontier pool order on).1
      (child ⟨W.count,W.data,(C.pin q.dom x).1⟩).1 = true ↔ Sat (network W.data) (domainSet (C.pin q.dom x).1)) :
    (covers C F H child q pool order points on).1 = true ↔
      ∀ x ∈ points, H.map x.value ∈ solutionImage C.scalars (network (frontier pool order on).1.data) (domainSet q.dom) := by
  let W := (frontier pool order on).1
  let frame : Frame n d := ⟨W.count,W.data,q.dom⟩
  let test := C.test F H child frame
  change (parameterMiss points test).1.isNone = true ↔ _
  rw [parameterMiss,findStored_result,Option.isNone_iff_eq_none,List.find?_eq_none]
  simp only [Prim.seq,Prim.negate,Bool.not_eq_true',Bool.not_eq_false]
  exact forall_congr' fun x => forall_congr' fun _ => C.test_spec F exactF H child frame correct x

def coversBound (N B probes query : Nat) := frontierBound N B + ((1+probes*((query+1)+4))+1)

theorem covers_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (pool : Vector (PoolRow q.rows) N) (order : List (Fin N)) (len : order.length ≤ N)
    (points : List (ProductPoint ps.get width.get)) (on : Vector Bool N) (W B G : Nat)
    (cap : ∀ i, C.widths.get i ≤ W) (cmp : ∀ i j, (strongerAt pool i j).2 ≤ B)
    (calls : ∀ E, let V := (frontier pool order on).1; (child ⟨V.count,V.data,E⟩).2 ≤ G) :
    (covers C F H child q pool order points on).2 ≤ coversBound N B points.length
      ((1+H.length*expandBound b W)+(chartPinBound n d b W+(1+G))) := by
  let V := (frontier pool order on).1
  let frame : Frame n d := ⟨V.count,V.data,q.dom⟩
  let query := C.test F H child frame
  let bound := (1+H.length*expandBound b W)+(chartPinBound n d b W+(1+G))
  have search := findStored_cost (fun x => Prim.seq (query x) Prim.negate) points (bound+1)
    (fun x => Nat.add_le_add_right (C.test_cost F H child frame W G cap calls x) 1)
  exact Nat.add_le_add (frontier_cost pool order len on B cmp) (Nat.add_le_add_right search 1)


def allActive (N : Nat) := Prim.tabulate N fun _ => Prim.ret true

theorem allActive_set (N : Nat) : selected (allActive N).1 = Finset.univ := by
  ext i
  simp only [selected,Finset.mem_univ,Finset.mem_filter,true_and,iff_true,allActive,Prim.tabulate_get]
  rfl

def selectCore {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (cover : Vector Bool N → Prim Bool) := do
  let size ← Prim.length pool
  let fuel ← Prim.add size.val 1
  let all ← allActive N
  prune order (strongerAt pool) cover fuel all

theorem selectCore_spec {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (complete : ∀ i, i ∈ order) (cover : Vector Bool N → Prim Bool)
    (miss : (cover (allActive N).1).1 = false) :
    let final := (selectCore pool order cover).1
    (cover final).1 = false ∧ Upward (strongerAt pool) final ∧
      ∀ i ∈ selected final, (minimal (strongerAt pool) final i).1 = true → (cover (without final i).1).1 = true := by
  have room : (selected (allActive N).1).card < N+1 := by simp [allActive_set]
  have up : Upward (strongerAt pool) (allActive N).1 := fun _ _ j _ => allActive_set N ▸ Finset.mem_univ j
  have result := (prune_spec order complete (strongerAt pool) cover _ _ room miss up).2
  have val : (selectCore pool order cover).1 = (prune order (strongerAt pool) cover (N+1) (allActive N).1).1 := by
    change (prune _ _ _ (pool.toArray.size+1) _).1 = _
    rw [Vector.size_toArray]
  dsimp only
  rw [val]; exact result

def selectCoreBound (N cmp cover : Nat) := 2 + (2+N*5) + (1+(N+1)*pruneBound N cmp cover)

theorem selectCore_cost {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (order : List (Fin N)) (len : order.length ≤ N) (cover : Vector Bool N → Prim Bool)
    (B F : Nat) (cmp : ∀ i j, (strongerAt pool i j).2 ≤ B) (hf : ∀ A, (cover A).2 ≤ F) :
    (selectCore pool order cover).2 ≤ selectCoreBound N B F := by
  have init := Prim.tabulate_cost (fun _ : Fin N => Prim.ret true) 0 (fun _ => Nat.le_refl 0)
  have p := prune_cost order len _ cover B F cmp hf (N+1) (allActive N).1
  change 1+(1+((allActive N).steps+(prune order _ cover (pool.toArray.size+1) _).steps)) ≤ _
  rw [Vector.size_toArray]
  change (allActive N).steps ≤ _ at init
  unfold selectCoreBound; omega

def criticalFrame (book : WeakeningBook d k) (C : MixedChart n d ps) (F : ProductFields ps.get)
    {width : Vector Nat b} (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (h : ∀ i, (q.rows.get i).arity ≤ k) := do
  let pool ← makePool book q.rows q.dom h
  let order ← indices pool.count
  let points ← parameterProbes ps width
  let final ← selectCore pool.data order (covers C F H child q pool.data order points)
  let W ← frontier pool.data order final
  return (⟨W.count,W.data,q.dom⟩ : Frame n d)

theorem criticalFrame_shape (w : Op (Fin d) a) (C : MixedChart n d ps) (F : ProductFields ps.get)
    {width : Vector Nat b} (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (cap : Bounded q.rows k r) :
    let W := (criticalFrame (prepareWeakening w k) C F H child q (fun i => (cap i).1)).1
    W.dom = q.dom ∧ W.rowCount ≤ q.rowCount*(weakeningWidth d k+1) ∧ Bounded W.rows k (max r ((d+1)^k)) := by
  let pool := (makePool (prepareWeakening w k) q.rows q.dom (fun i => (cap i).1)).1
  let order := (indices pool.count).1
  let final := (selectCore pool.data order (covers C F H child q pool.data order (parameterProbes ps width).1)).1
  have len : order.length = pool.count := by rw [show order = _ from indices_value _,List.length_finRange]
  refine ⟨rfl,?_,frontier_bounded pool.data order final (fun i => (cap i).1) (pool_tuples w q.rows q.dom cap)⟩
  exact (frontier_count pool.data order final).trans (len.le.trans (pool_count w q.rows q.dom (fun i => (cap i).1)))

theorem probe_count (ps width : Vector Nat b) (W : Nat) (cap : ∀ i, width.get i ≤ W) :
    (parameterProbes ps width).1.length ≤ b*W+1 := by
  let z := (zeroProduct ps width).1
  have size (xs : List (Fin b)) : (xs.flatMap (fun i => (blockProbes z i).1)).length ≤ xs.length*W := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons i xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add ((blockProbes_length z i).le.trans (cap i)) ih).trans_eq (Nat.add_comm ..)
  change (_ :: (flattenBefore (blockProbes z) b _ []).1).length ≤ _
  rw [List.length_cons,flattenBefore_value]
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil]
  apply Nat.add_le_add_right
  simpa only [List.length_finRange] using size (List.finRange b)

def criticalFrameBound (n m d k r b W depth child : Nat) :=
  let N := m*(weakeningWidth d k+1)
  let B := comparisonBound k (max r ((d+1)^k))
  let query := (1+depth*expandBound b W)+(chartPinBound n d b W+(1+child))
  poolBound m d k r+(1+N*9)+(parameterProbesBound b W)+selectCoreBound N B (coversBound N B (b*W+1) query)+frontierBound N B


theorem criticalFrame_cost (w : Op (Fin d) a) (C : MixedChart n d ps) (F : ProductFields ps.get)
    {width : Vector Nat b} (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (q : Frame n d) (cap : Bounded q.rows k r) (W G : Nat) (cols : ∀ i, C.widths.get i ≤ W)
    (calls : ∀ f : Frame n d, f.rowCount ≤ q.rowCount*(weakeningWidth d k+1) →
      Bounded f.rows k (max r ((d+1)^k)) → (child f).2 ≤ G) :
    (criticalFrame (prepareWeakening w k) C F H child q (fun i => (cap i).1)).2 ≤
      criticalFrameBound n q.rowCount d k r b W H.length G := by
  let make := makePool (prepareWeakening w k) q.rows q.dom (fun i => (cap i).1)
  let pool := make.1
  let N := q.rowCount*(weakeningWidth d k+1)
  let B := comparisonBound k (max r ((d+1)^k))
  let order := (indices pool.count).1
  let points := (parameterProbes ps width).1
  let query := (1+H.length*expandBound b W)+(chartPinBound n d b W+(1+G))
  let cover := covers C F H child q pool.data order points
  have orderLen : order.length = pool.count := (congrArg List.length (indices_value _)).trans List.length_finRange
  have count : pool.count ≤ N := pool_count w q.rows q.dom _
  have curr i := (H.width_le i).trans (cols i)
  have pointCount : points.length ≤ b*W+1 := probe_count ps width W curr
  have cmp := strongerAt_cost pool.data (fun i => (cap i).1) (pool_tuples w q.rows q.dom cap)
  have coverCost (A) : (cover A).2 ≤ coversBound pool.count B (b*W+1) query := by
    apply (covers_cost C F H child q pool.data order orderLen.le points A W B G cols cmp ?_).trans
    · unfold coversBound; gcongr
    · intro E
      exact calls _ ((frontier_count pool.data order A).trans (orderLen.le.trans count))
        (frontier_bounded pool.data order A (fun i => (cap i).1) (pool_tuples w q.rows q.dom cap))
  let choose := selectCore pool.data order cover
  let S := (frontier pool.data order choose.1)
  have cb := selectCore_cost pool.data order orderLen.le cover B _ cmp coverCost
  have fb := frontier_cost pool.data order orderLen.le choose.1 B cmp
  have sel : choose.steps ≤ selectCoreBound N B (coversBound N B (b*W+1) query) := by
    apply cb.trans; unfold selectCoreBound pruneBound removableBound coversBound frontierBound; gcongr
  have pack : S.steps ≤ frontierBound N B := by apply fb.trans; unfold frontierBound; gcongr
  have inds := (indices_cost pool.count).trans (show _ ≤ 1+N*9 by gcongr)
  have probes := parameterProbes_cost ps width W curr
  have localCost : make.steps ≤ poolBound q.rowCount d k r := pool_cost w q.rows q.dom cap
  change make.steps+((indices pool.count).steps+((parameterProbes ps width).steps+(choose.steps+(S.steps+0)))) ≤ _
  change _ ≤ poolBound q.rowCount d k r+(1+N*9)+parameterProbesBound b W+
    selectCoreBound N B (coversBound N B (b*W+1) query)+frontierBound N B
  omega


end Crucial

def firstChange (D : Board n d Bool) (probe : Prim (Board n d Bool)) (next : Unit → Prim (Board n d Bool)) := do
  let E ← probe
  let same ← domainEq E D
  Prim.branch same next (fun _ => Prim.ret E)

theorem firstChange_value (D : Board n d Bool) (probe : Prim (Board n d Bool)) (next : Unit → Prim (Board n d Bool)) :
    domainSet (firstChange D probe next).1 =
      if domainSet probe.1 ≠ domainSet D then domainSet probe.1 else domainSet (next ()).1 := by
  change domainSet (Prim.branch (domainEq probe.1 D).1 _ _).1 = _
  by_cases h : domainSet probe.1 = domainSet D
  · rw [(domainEq_spec ..).mpr h,ite_eq_right (not_not_intro h)]; rfl
  · rw [Bool.eq_false_iff.mpr (fun yes => h ((domainEq_spec ..).mp yes)),ite_eq_left h]; rfl

theorem firstChange_cost (D : Board n d Bool) (probe : Prim (Board n d Bool)) (next : Unit → Prim (Board n d Bool))
    (B G : Nat) (hb : probe.2 ≤ B) (hg : (next ()).2 ≤ G) :
    (firstChange D probe next).2 ≤ B+(eqBound n d+(1+G)) := by
  have e : (domainEq probe.1 D).2 ≤ eqBound n d := domainEq_cost .. 
  change probe.steps+((domainEq probe.1 D).steps+(Prim.branch (domainEq probe.1 D).1 _ _).steps) ≤ _
  cases (domainEq probe.1 D).1 <;> simp only [Prim.branch,Prim.ret] <;> omega

def regularFrontier (proj : ProjectionBook k) (weak : WeakeningBook d k) (child : Frame n d → Prim Bool)
    (q : Frame n d) (h : ∀ i, (q.rows.get i).arity ≤ k) :=
  firstChange q.dom (cycle q.rows q.dom) fun _ =>
    firstChange q.dom (filterProjections proj q.rows q.dom h (fun Q E => child ⟨q.rowCount,Q,E⟩)) fun _ =>
      relaxedPins weak child q h

theorem regularFrontier_value (w : Op (Fin d) (a+2)) (child : Frame n d → Prim Bool) (q : Frame n d)
    (cap : Bounded q.rows k r) (sufficient : (d+1)^k ≤ r) (agree : Agrees child sub k r) :
    domainSet (regularFrontier (projectionBook k) (prepareWeakening w k) child q (fun i => (cap i).1)).1 =
      PolyWeakening.regularDomains sub w (network q.rows) (domainSet q.dom) := by
  rw [regularFrontier,firstChange_value,firstChange_value,cycle_network,
    relaxedPins_spec w q cap sufficient agree,
    filterProjections_spec_on q.rows q.dom _ sub _ (fun mask E => agree ⟨_,_,E⟩ (projectedRowsAt_bounded q.rows q.dom cap mask))]
  rfl

def regularFrontierBound (n m d k r proj weak : Nat) :=
  cycleBound n m d k r+(eqBound n d+(1+(projectionBound n m d k r proj+(eqBound n d+(1+relaxedBound n m d k r weak)))))

theorem regularFrontier_cost (w : Op (Fin d) (a+2)) (child : Frame n d → Prim Bool) (q : Frame n d)
    (cap : Bounded q.rows k r) (P G : Nat)
    (projected : ∀ Q E, (child ⟨q.rowCount,Q,E⟩).2 ≤ P)
    (weakened : ∀ f : Frame n d, f.rowCount ≤ q.rowCount*PolyMeter.scopeTables d k → (child f).2 ≤ G) :
    (regularFrontier (projectionBook k) (prepareWeakening w k) child q (fun i => (cap i).1)).2 ≤
      regularFrontierBound n q.rowCount d k r P G := by
  apply firstChange_cost _ _ _ _ _ (cycle_cost q.rows q.dom cap)
  apply firstChange_cost _ _ _ _ _ (filterProjections_cost q.rows q.dom cap _ P projected)
  exact relaxedPins_cost w q cap G weakened

structure LinearBook (d k : Nat) where
  weak : WeakeningBook d k
  count : Nat
  primes : Vector Nat count
  fields : ProductFields primes.get
  logWidth : Nat

inductive SliceStep (n d : Nat) (ps width : Vector Nat b) where
  | finish (answer : Bool ⊕ Board n d Bool)
  | next (cut : BlockCut ps.get width)

namespace SliceStep

def fromCut (res : Option (BlockCut ps.get width)) : Prim (SliceStep n d ps width) := do
  let _ ← Prim.tag
  match res with
  | none => return .finish (.inl false)
  | some c => return .next c

def fromComponent (F : ProductFields ps.get) (width : Vector Nat b) (result : ComponentResult (ProductRow ps.get width.get)) :
    Prim (SliceStep n d ps width) := do
  let _ ← Prim.tag
  match result with
  | .clear => return .finish (.inl true)
  | .empty => return .finish (.inl false)
  | .row r => Prim.seq (cutFamily F width r) fromCut

end SliceStep

def branchOn (test : Prim Bool) (yes no : Unit → Prim α) := Prim.seq test fun b => Prim.branch b yes no

theorem branchOn_cost (test : Prim Bool) (yes no : Unit → Prim α) (T Y N : Nat)
    (hc : test.2 ≤ T) (hy : (yes ()).2 ≤ Y) (hn : (no ()).2 ≤ N) :
    (branchOn test yes no).2 ≤ T+1+(Y+N) := by
  change test.steps+(Prim.branch test.1 yes no).steps ≤ _
  cases test.1 <;> simp only [Prim.branch] <;> omega

def onOption (opt : Prim (Option α)) (none : Unit → Prim β) (some : α → Prim β) : Prim β := do
  let x ← opt
  let _ ← Prim.tag
  match x with
  | .none => none ()
  | .some y => some y

theorem onOption_cost (opt : Prim (Option α)) (none : Unit → Prim β) (some : α → Prim β) (T N Y : Nat)
    (hc : opt.2 ≤ T) (hn : (none ()).2 ≤ N) (hy : ∀ x, (some x).2 ≤ Y) :
    (onOption opt none some).2 ≤ T+1+(N+Y) := by
  change opt.steps+(1+(match opt.1 with | .none => none () | .some x => some x).steps) ≤ _
  cases opt.1 with
  | none => change opt.steps+(1+(none ()).steps) ≤ _; omega
  | some x => have hit := hy x; change opt.steps+(1+(some x).steps) ≤ _; omega

def guarded (rows : Vector (Constraint n d) m) (k r : Nat) (failed : α) (f : Bounded rows k r → Prim α) :=
  Prim.seqEq (shapeCheck k r rows) fun ok eqn =>
    Prim.seq Prim.tag fun _ => if yes : ok = true then f ((shapeCheck_spec rows).mp (eqn ▸ yes)) else Prim.ret failed

theorem guarded_cost (rows : Vector (Constraint n d) m) (k r : Nat) (failed : α) (f : Bounded rows k r → Prim α)
    (B : Nat) (bound : ∀ cap, (f cap).2 ≤ B) : (guarded rows k r failed f).2 ≤ (2+m*(6+r*4+6))+1+B := by
  have ck := shapeCheck_cost (k := k) (r := r) rows
  change (shapeCheck k r rows).steps+(1+Prim.steps (α := α) (if yes : (shapeCheck k r rows).1 = true then f ((shapeCheck_spec rows).mp yes) else Prim.ret failed)) ≤ _
  split
  next yes => have run := bound ((shapeCheck_spec rows).mp yes); omega
  next => change _+(1+0) ≤ _; omega

def MixedChart.refineMiss (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (colours : List (Fin d)) (W : Frame n d)
    (child : Frame n d → Prim Bool) (t : ProductPoint ps.get width.get) : Prim (SliceStep n d ps width) :=
  onOption (findRoot W.rows W.dom)
    (fun _ => Prim.seq (C.linkedCut F H child W t) SliceStep.fromCut)
    (fun root => Prim.seq (C.nonlinked F H colours W root child t) (SliceStep.fromComponent F width))

def MixedChart.checkFrontier (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (tables : DomainTables d k) (weak : WeakeningBook d k)
    (W : Frame n d) (child : Frame n d → Prim Bool) (t : ProductPoint ps.get width.get) : Prim (SliceStep n d ps width) :=
  guarded W.rows k tables.tupleLimit (.finish (.inl false)) fun cap => do
    let E ← regularFrontier tables.projection weak child W (fun i => (cap i).1)
    branchOn (domainEq E W.dom) (fun _ => C.refineMiss F H tables.colours W child t) (fun _ => Prim.ret (.finish (.inr E)))

def MixedChart.searchFrontier (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (tables : DomainTables d k) (weak : WeakeningBook d k)
    (q : Frame n d) (arity : ∀ i, (q.rows.get i).arity ≤ k) (child : Frame n d → Prim Bool) : Prim (SliceStep n d ps width) := do
  let W ← Crucial.criticalFrame weak C F H child q arity
  let points ← parameterProbes ps width
  onOption (parameterMiss points (C.test F H child W)) (fun _ => Prim.ret (.finish (.inl true)))
    (C.checkFrontier F H tables weak W child)

def noParameters (width : Vector Nat b) := Prim.allVec width zeroWord

def MixedChart.linearRound (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (tables : DomainTables d k) (weak : WeakeningBook d k)
    (q : Frame n d) (arity : ∀ i, (q.rows.get i).arity ≤ k) (child : Frame n d → Prim Bool) : Prim (SliceStep n d ps width) := do
  let z ← zeroProduct ps width
  branchOn (C.test F H child q z) (fun _ => Prim.ret (.finish (.inl true))) fun _ =>
    branchOn (noParameters width) (fun _ => Prim.ret (.finish (.inl false))) fun _ =>
      C.searchFrontier F H tables weak q arity child

structure ChartState (ps start : Vector Nat b) where
  width : Vector Nat b
  history : CutHistory ps.get start width

def iterateSlices {ps start : Vector Nat b} (step : (s : ChartState ps start) → Prim (SliceStep n d ps s.width)) :
    Nat → ChartState ps start → Prim (Bool ⊕ Board n d Bool) :=
  Prim.down (ctx := fun _ => ChartState ps start) (out := fun _ => Bool ⊕ Board n d Bool)
    (fun _ => Prim.ret (.inl false)) (fun _ s prev => do
      let action ← step s
      let _ ← Prim.tag
      match action with
      | .finish y => return y
      | .next cut => prev ⟨cut.widths,s.history.extend cut⟩)

def linearResidual (tables : DomainTables d k) (book : LinearBook d k) : Residual n d := fun child q =>
  guarded q.rows k tables.tupleLimit (.inl false) fun cap => do
    let C ← mixedChart book.primes tables.fibres q.dom
    let vars ← Prim.length q.dom
    let size ← Prim.mul vars.val book.logWidth
    let fuel ← Prim.add size 1
    iterateSlices (fun s => C.linearRound book.fields s.history tables book.weak q (fun i => (cap i).1) child)
      fuel ⟨C.widths,.initial⟩


def pinQueryBound (n d b W depth G : Nat) := (1+depth*expandBound b W)+(chartPinBound n d b W+(1+G))

def refineBound (n m d k r b P W depth G : Nat) :=
  rootBound n m d k r+1+((linkedCutBound b P W (pinQueryBound n d b W depth G)+1)+
    (nonlinkedBound n m d k r b P W depth G+(1+((5+60*(W+1)^2+(2+b*8))+1))))

theorem SliceStep.fromComponent_cost (F : ProductFields ps.get) {w : Vector Nat b}
    (res : ComponentResult (ProductRow ps.get w.get)) (W : Nat) (cap : ∀ i, w.get i ≤ W) :
    (fromComponent (n := n) (d := d) F w res).2 ≤ 1+((5+60*(W+1)^2+(2+b*8))+1) := by
  cases res with
  | clear | empty => change 1+0 ≤ _; omega
  | row r =>
    have family := (cutFamily_cost F w r).trans (show _ ≤ 5+60*(W+1)^2+(2+b*8) by gcongr; exact cap _)
    have one : (fromCut (n := n) (d := d) (cutFamily F w r).1).2 = 1 := by
      cases (cutFamily F w r).1 <;> rfl
    change 1+((cutFamily F w r).steps+(fromCut (n := n) (d := d) _).steps) ≤ _
    rw [one]; omega

theorem MixedChart.refineMiss_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (q : Frame n d) (child : Frame n d → Prim Bool)
    (t : ProductPoint ps.get width.get) (cap : Bounded q.rows k r) (P W G : Nat)
    (moduli : ∀ i, ps.get i ≤ P) (cols : ∀ i, C.widths.get i ≤ W) (calls : ∀ E, (child {q with dom := E}).2 ≤ G) :
    (C.refineMiss F H (List.finRange d) q child t).2 ≤ refineBound n q.rowCount d k r b P W H.length G := by
  apply onOption_cost _ _ _ _ _ _ (findRoot_cost _ _ cap)
  · apply Nat.add_le_add (C.linkedCut_cost F H child q P W G moduli cols calls t)
    cases (C.linkedCut F H child q t).1 <;> exact Nat.le_refl 1
  · intro u
    exact Nat.add_le_add (C.nonlinked_cost F H q u child t cap P W G moduli cols calls)
      (SliceStep.fromComponent_cost F _ W (fun i => (H.width_le i).trans (cols i)))

def checkFrontierBound (n m d k r b P W depth G : Nat) :=
  (2+m*(6+r*4+6))+1+(regularFrontierBound n m d k r G G+(eqBound n d+1+(refineBound n m d k r b P W depth G+0)))

theorem MixedChart.checkFrontier_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (catalog : PolyPreprocess.Catalog d) (q : Frame n d)
    (child : Frame n d → Prim Bool) (t : ProductPoint ps.get width.get) (k r P W G : Nat)
    (moduli : ∀ i, ps.get i ≤ P) (cols : ∀ i, C.widths.get i ≤ W)
    (calls : ∀ f : Frame n d, f.rowCount ≤ q.rowCount*(PolyMeter.scopeTables d k+1) → (child f).2 ≤ G) :
    (C.checkFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q child t).2 ≤
      checkFrontierBound n q.rowCount d k r b P W H.length G := by
  have e : q.rowCount ≤ q.rowCount*(PolyMeter.scopeTables d k+1) := by rw [Nat.mul_succ]; omega
  have weaker := Nat.mul_le_mul_left q.rowCount (Nat.le_succ (PolyMeter.scopeTables d k))
  apply guarded_cost
  intro cap
  apply Nat.add_le_add (regularFrontier_cost catalog.apply child q cap G G (fun Q X => calls ⟨_,Q,X⟩ e) (fun f h => calls f (h.trans weaker)))
  apply branchOn_cost _ _ _ _ _ _ (domainEq_cost ..) _ (Nat.le_refl 0)
  exact C.refineMiss_cost F H q child t cap P W G moduli cols (fun E => calls {q with dom := E} e)

theorem checkFrontierBound_mono (h : m ≤ M) (depthLe : t ≤ T) :
    checkFrontierBound n m d k r b P W t G ≤ checkFrontierBound n M d k r b P W T G := by
  unfold checkFrontierBound regularFrontierBound refineBound nonlinkedBound blockResultBound componentQueryBound
    linkedCutBound pinQueryBound learnRowsBound scanBound recoveryBound examineBound pullBound sampleBound
    relaxedBound weakVectorBound projectionBound rootBound splitBound componentBound occursBound floodBound adjBound
    cycleBound passBound boardBound
  gcongr

def childrenLimit (m d k : Nat) := (m*(weakeningWidth d k+1))*(PolyMeter.scopeTables d k+1)

def searchFrontierBound (n m d k r b P W depth G : Nat) :=
  let N := m*(weakeningWidth d k+1)
  Crucial.criticalFrameBound n m d k r b W depth G+parameterProbesBound b W+
    ((1+(b*W+1)*((pinQueryBound n d b W depth G+1)+4))+1+(0+checkFrontierBound n N d k r b P W depth G))

theorem MixedChart.searchFrontier_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (catalog : PolyPreprocess.Catalog d) (q : Frame n d) (cap : Bounded q.rows k r)
    (child : Frame n d → Prim Bool) (P W G : Nat) (moduli : ∀ i, ps.get i ≤ P) (cols : ∀ i, C.widths.get i ≤ W)
    (calls : ∀ f : Frame n d, f.rowCount ≤ childrenLimit q.rowCount d k → (child f).2 ≤ G) :
    (C.searchFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q (fun i => (cap i).1) child).2 ≤
      searchFrontierBound n q.rowCount d k r b P W H.length G := by
  let get := Crucial.criticalFrame (prepareWeakening catalog.apply k) C F H child q (fun i => (cap i).1)
  let frame := get.1
  let N := q.rowCount*(weakeningWidth d k+1)
  have limit : N ≤ childrenLimit q.rowCount d k := by change N ≤ N*(_+1); rw [Nat.mul_succ]; omega
  have shape : frame.rowCount ≤ N := (Crucial.criticalFrame_shape catalog.apply C F H child q cap).2.1
  have make : get.steps ≤ _ := Crucial.criticalFrame_cost catalog.apply C F H child q cap W G cols (fun f h _ => calls f (h.trans limit))
  have curr i := (H.width_le i).trans (cols i)
  let points := (parameterProbes ps width).1
  let query := C.test F H child frame
  have qc x := C.test_cost F H child frame W G cols (fun E => calls {frame with dom := E} (shape.trans limit)) x
  have scan := findStored_cost (fun x => Prim.seq (query x) Prim.negate) points (pinQueryBound n d b W H.length G+1)
    (fun x => Nat.add_le_add_right (qc x) 1)
  have miss : (parameterMiss points query).2 ≤ 1+(b*W+1)*((pinQueryBound n d b W H.length G+1)+4) :=
    scan.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Crucial.probe_count ps width W curr)) 1)
  have choose := onOption_cost (parameterMiss points query) (fun _ => Prim.ret (SliceStep.finish (.inl true)))
    (C.checkFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) frame child) _ 0 _ miss (Nat.le_refl 0)
    (fun t => (C.checkFrontier_cost F H catalog frame child t k r P W G moduli cols (fun f h => calls f (h.trans
      (Nat.mul_le_mul_right _ shape)))).trans (checkFrontierBound_mono shape (Nat.le_refl H.length)))
  change get.steps+((parameterProbes ps width).steps+_) ≤ _
  exact (Nat.add_le_add make (Nat.add_le_add (parameterProbes_cost ps width W curr) choose)).trans_eq (Nat.add_assoc ..).symm

def linearRoundBound (n m d k r b P W depth G : Nat) :=
  (2+b*((1+(2+W*5))+5))+(pinQueryBound n d b W depth G+1+(0+((2+b*(1+6))+1+(0+searchFrontierBound n m d k r b P W depth G))))

theorem MixedChart.linearRound_cost (C : MixedChart n d ps) (F : ProductFields ps.get) {width : Vector Nat b}
    (H : CutHistory ps.get C.widths width) (catalog : PolyPreprocess.Catalog d) (q : Frame n d)
    (cap : Bounded q.rows k r) (child : Frame n d → Prim Bool) (P W G : Nat)
    (moduli : ∀ i, ps.get i ≤ P) (cols : ∀ i, C.widths.get i ≤ W)
    (calls : ∀ f : Frame n d, f.rowCount ≤ childrenLimit q.rowCount d k → (child f).2 ≤ G) :
    (C.linearRound F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q (fun i => (cap i).1) child).2 ≤
      linearRoundBound n q.rowCount d k r b P W H.length G := by
  have limit : q.rowCount ≤ childrenLimit q.rowCount d k := by unfold childrenLimit; simp only [Nat.mul_succ]; omega
  apply Nat.add_le_add (zeroProduct_cost ps width W (fun i => (H.width_le i).trans (cols i)))
  apply branchOn_cost _ _ _ _ _ _ (C.test_cost F H child q W G cols (fun E => calls {q with dom := E} limit) _) (Nat.le_refl 0)
  apply branchOn_cost _ _ _ _ _ _ (Prim.allVec_cost width zeroWord 1 (fun x => (zeroWord_cost x).le)) (Nat.le_refl 0)
  exact C.searchFrontier_cost F H catalog q cap child P W G moduli cols calls


theorem iterateSlices_cost {ps start : Vector Nat b}
    (step : (s : ChartState ps start) → Prim (SliceStep n d ps s.width))
    (N B : Nat) (bound : ∀ s, s.history.length ≤ N → (step s).2 ≤ B)
    (fuel : Nat) (s : ChartState ps start) (room : s.history.length+fuel ≤ N) :
    (iterateSlices step fuel s).2 ≤ 1+fuel*(B+4) := by
  induction fuel generalizing s with
  | zero => simp [iterateSlices,Prim.down,Prim.ret]
  | succ fuel ih =>
    have one := bound s (by omega)
    rw [Nat.succ_mul]
    change 1+(1+((step s).steps+(1+(match (step s).1 with
      | .finish y => Prim.ret y
      | .next cut => Prim.call fun _ => iterateSlices step fuel ⟨cut.widths,s.history.extend cut⟩).steps))) ≤ _
    cases (step s).1 with
    | finish y => change 1+(1+((step s).steps+(1+0))) ≤ _; omega
    | next cut =>
      have next := ih ⟨cut.widths,s.history.extend cut⟩ (by change s.history.length+1+fuel ≤ N; omega)
      change 1+(1+((step s).steps+(1+(1+(iterateSlices step fuel ⟨cut.widths,s.history.extend cut⟩).steps)))) ≤ _
      omega

theorem linearRoundBound_depth (ht : depth ≤ D) :
    linearRoundBound n m d k r b P W depth G ≤ linearRoundBound n m d k r b P W D G := by
  unfold linearRoundBound searchFrontierBound
  dsimp only
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · unfold pinQueryBound; gcongr
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add_left
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    unfold Crucial.criticalFrameBound Crucial.selectCoreBound Crucial.coversBound Crucial.pruneBound Crucial.removableBound
    dsimp only
    gcongr
  apply Nat.add_le_add
  · unfold pinQueryBound; gcongr
  exact Nat.add_le_add_left (checkFrontierBound_mono (Nat.le_refl _) ht) 0

def residualBound (n m d k r b P L logWidth G : Nat) :=
  let W := n*L
  let fuel := n*logWidth+1
  (2+m*(6+r*4+6))+1+(((2+b*((1+chartBlockBound n d L)+5))+(2+b*8))+
    (3+(1+fuel*(linearRoundBound n m d k r b P W fuel G+4))))

theorem linearResidual_cost (catalog : PolyPreprocess.Catalog d) (k r : Nat) (ps : Vector Nat b) (F : ProductFields ps.get)
    (logWidth P : Nat) (moduli : ∀ i, ps.get i ≤ P) (q : Frame n d) (child : Frame n d → Prim Bool)
    (G : Nat) (calls : ∀ f : Frame n d, f.rowCount ≤ childrenLimit q.rowCount d k → (child f).2 ≤ G) :
    (linearResidual (DomainTables.prepare catalog k r) ⟨prepareWeakening catalog.apply k,b,ps,F,logWidth⟩ child q).2 ≤
      residualBound n q.rowCount d k r b P (chartWidth catalog) logWidth G := by
  apply guarded_cost
  intro cap
  let C := (mixedChart ps (prepareFibre catalog) q.dom).1
  let fuel := n*logWidth+1
  let T := DomainTables.prepare catalog k r
  let step (s : ChartState ps C.widths) := C.linearRound F s.history T (prepareWeakening catalog.apply k) q (fun i => (cap i).1) child
  have width := mixedChart_width ps catalog q.dom
  let W := n*chartWidth catalog
  have run (s : ChartState ps C.widths) (depth : s.history.length ≤ fuel) :
      (step s).2 ≤ linearRoundBound n q.rowCount d k r b P W fuel G :=
    (C.linearRound_cost F s.history catalog q cap child P W G moduli width calls).trans (linearRoundBound_depth depth)
  have loop := iterateSlices_cost step fuel _ run fuel ⟨C.widths,.initial⟩ (by change 0+fuel ≤ fuel; omega)
  have setup := mixedChart_cost ps catalog q.dom
  change (mixedChart _ _ _).steps+(1+(1+(1+(iterateSlices step (q.dom.toArray.size*logWidth+1) _).steps))) ≤ _
  rw [Vector.size_toArray]
  change _+ (1+(1+(1+(iterateSlices step fuel ⟨C.widths,.initial⟩).steps))) ≤ _
  apply Nat.add_le_add setup
  change 1+(1+(1+_)) ≤ 3+(1+fuel*(linearRoundBound n q.rowCount d k r b P W fuel G+4))
  omega


private theorem powerPolynomial {f : Nat → Nat → Nat} (h : PolyBound f) (e : Nat) :
    PolyBound (fun n m => (f n m)^e) := by
  induction e with
  | zero => simpa only [pow_zero] using bound_const 1
  | succ e ih => simpa only [pow_succ] using bound_mul ih h

local macro "polynomial_arithmetic" : tactic =>
  `(tactic| repeat' first | with_reducible assumption | with_reducible exact bound_vars | with_reducible exact bound_rows | with_reducible exact bound_const _ | with_reducible apply bound_add | with_reducible apply bound_mul | with_reducible apply powerPolynomial)

private theorem equationBounds {w t g : Nat → Nat → Nat} (hw : PolyBound w) (ht : PolyBound t) (hg : PolyBound g)
    (d b P : Nat) : PolyBound (fun n m => linkedCutBound b P (w n m) (pinQueryBound n d b (w n m) (t n m) (g n m))) ∧
      PolyBound (fun n m => examineBound b (w n m) (t n m)) := by
  constructor
  · unfold linkedCutBound recoveryBound pinQueryBound expandBound chartPinBound boardBound
    polynomial_arithmetic
  · unfold examineBound pullBound sampleBound expandBound
    polynomial_arithmetic

private theorem networkBounds {rows g : Nat → Nat → Nat} (hr : PolyBound rows) (hg : PolyBound g) (d k r : Nat) :
    PolyBound (fun n m => regularFrontierBound n (rows n m) d k r (g n m) (g n m)) ∧
    PolyBound (fun n m => rootBound n (rows n m) d k r) ∧ PolyBound (fun n m => componentBound n (rows n m) d k r) := by
  have cloud : PolyBound (fun n m => floodBound n (rows n m) d k r) := by
    unfold floodBound adjBound floodPassBound boardBound; polynomial_arithmetic
  refine ⟨?_,?_,?_⟩
  · unfold regularFrontierBound relaxedBound weakVectorBound cycleBound passBound projectionBound eqBound tightenBound boardBound
    polynomial_arithmetic
  · unfold rootBound splitBound occursBound; polynomial_arithmetic
  · unfold componentBound occursBound boardBound; polynomial_arithmetic

private theorem nonlinkedPolynomial {rows w t g : Nat → Nat → Nat} (hr : PolyBound rows)
    (hw : PolyBound w) (ht : PolyBound t) (hg : PolyBound g) (d k r b P : Nat) :
    PolyBound (fun n m => nonlinkedBound n (rows n m) d k r b P (w n m) (t n m) (g n m)) := by
  have comp := (networkBounds hr hg d k r).2.2
  have examine := (equationBounds hw ht hg d b P).2
  have learn : PolyBound (fun n m => learnRowsBound P (w n m) (componentQueryBound n (rows n m) d k r (w n m) (g n m))) := by
    unfold learnRowsBound scanBound probeBuildBound recoveryBound componentQueryBound maskBoardBound boardBound
    polynomial_arithmetic
  unfold nonlinkedBound blockResultBound expandBound boardBound
  polynomial_arithmetic

private theorem checkFrontierPolynomial {rows w t g : Nat → Nat → Nat} (hr : PolyBound rows)
    (hw : PolyBound w) (ht : PolyBound t) (hg : PolyBound g) (d k r b P : Nat) :
    PolyBound (fun n m => checkFrontierBound n (rows n m) d k r b P (w n m) (t n m) (g n m)) := by
  obtain ⟨regular,root,_⟩ := networkBounds hr hg d k r
  have linked := (equationBounds hw ht hg d b P).1
  have nonlinked := nonlinkedPolynomial hr hw ht hg d k r b P
  unfold checkFrontierBound refineBound eqBound
  polynomial_arithmetic

private theorem criticalPolynomial {w t g : Nat → Nat → Nat} (hw : PolyBound w) (ht : PolyBound t)
    (hg : PolyBound g) (d k r b : Nat) :
    PolyBound (fun n m => Crucial.criticalFrameBound n m d k r b (w n m) (t n m) (g n m)) := by
  have cover : PolyBound (fun n m => Crucial.coversBound (m*(weakeningWidth d k+1)) (Crucial.comparisonBound k (max r ((d+1)^k)))
      (b*w n m+1) ((1+t n m*expandBound b (w n m))+(chartPinBound n d b (w n m)+(1+g n m)))) := by
    unfold Crucial.coversBound Crucial.frontierBound expandBound chartPinBound boardBound
    polynomial_arithmetic
  unfold Crucial.criticalFrameBound
  dsimp only
  unfold Crucial.poolBound parameterProbesBound blockProbesBound Crucial.selectCoreBound Crucial.pruneBound Crucial.removableBound Crucial.frontierBound
  polynomial_arithmetic

private theorem residualBound_polynomial {g : Nat → Nat → Nat} (hg : PolyBound g) (d k r b P L logWidth : Nat) :
    PolyBound (fun n m => residualBound n m d k r b P L logWidth (g n m)) := by
  let w (n _ : Nat) := n*L
  let t (n _ : Nat) := n*logWidth+1
  have hw : PolyBound w := bound_mul bound_vars (bound_const L)
  have ht : PolyBound t := bound_add (bound_mul bound_vars (bound_const logWidth)) (bound_const 1)
  have pn := criticalPolynomial hw ht hg d k r b
  have frontier := checkFrontierPolynomial (bound_mul bound_rows (bound_const (weakeningWidth d k+1))) hw ht hg d k r b P
  have round : PolyBound (fun n m => linearRoundBound n m d k r b P (w n m) (t n m) (g n m)) := by
    unfold linearRoundBound searchFrontierBound
    dsimp only
    unfold pinQueryBound expandBound chartPinBound boardBound parameterProbesBound blockProbesBound
    polynomial_arithmetic
  unfold residualBound
  dsimp only
  unfold chartBlockBound
  polynomial_arithmetic

theorem linearResidual_polynomial (catalog : PolyPreprocess.Catalog d) (k r : Nat) (ps : Vector Nat b)
    (F : ProductFields ps.get) (logWidth : Nat) :
    ResidualPolynomial (fun {n} => linearResidual (n := n) (DomainTables.prepare catalog k r)
      ⟨prepareWeakening catalog.apply k,b,ps,F,logWidth⟩) k r := by
  intro f hf
  obtain ⟨c,e,bound⟩ := hf
  let P := Finset.univ.sup ps.get
  let g (n m : Nat) := c*(n+childrenLimit m d k+1)^e
  have hg : PolyBound g := by unfold g childrenLimit; polynomial_arithmetic
  refine ⟨_,residualBound_polynomial hg d k r b P (chartWidth catalog) logWidth,?_⟩
  intro n child capped q _
  apply linearResidual_cost catalog k r ps F logWidth P (fun i => Finset.le_sup (f := ps.get) (Finset.mem_univ i))
  intro f' h
  exact (capped f').trans ((bound n f'.rowCount).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left h n) 1) e)))



open Search PolyPreprocess PolyCoordinate PolyLaws StoredGaussian

variable {b : Nat} {ps : Vector Nat b}

/-- Occurrences of columns retain their variable and their position in
the catalogue leaf, even if two stored digit vectors coincide. -/
def labelledBlock (cols : Fin n → ChartData d) (p : Nat) :=
  (places cols).filter (fun l => (entry cols l).modulus == p+1)

theorem labelledBlock_model (catalog : Catalog d) (D : State n d) (p : Nat) :
    let cols := columnsAt catalog.charts D
    (labelledBlock cols p).map (fun l => columnModel l.1 p (entry cols l)) = chartBlockModel catalog D p := by
  let cols := columnsAt catalog.charts D
  change ((places cols).filter _).map _ = _
  rw [places,List.filter_flatMap,List.map_flatMap]
  apply List.flatMap_congr
  intro v _
  have all : (List.finRange (cols v).length).map (cols v).get = cols v := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  change (((List.finRange (cols v).length).map (fun j => (⟨v,j⟩ : Place cols))).filter _).map _ = ((cols v).filter _).map _
  rw [List.filter_map,List.map_map]
  conv_rhs => rw [← all]
  rw [List.filter_map,List.map_map]
  rfl

def ChartLabels (C : MixedChart n d ps) (cols : Fin n → ChartData d) : Prop :=
  ∀ i, (C.columns i).1.toList = (labelledBlock cols (ps.get i)).map (fun l => columnModel l.1 (ps.get i) (entry cols l))

theorem mixedChart_labels (ps : Vector Nat b) (catalog : Catalog d) (D : Board n d Bool) :
    ChartLabels (mixedChart ps (prepareFibre catalog) D).1 (columnsAt catalog.charts (domainSet D)) :=
  fun i => (mixedChart_columns ps catalog D i).trans (labelledBlock_model catalog _ _).symm

theorem labelWidth (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols) (i : Fin b) :
    C.widths.get i = (labelledBlock cols (ps.get i)).length := by
  simpa only [Vector.length_toList,List.length_map] using congrArg List.length (labels i)

def labelAt (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols)
    (i : Fin b) (j : Fin (C.widths.get i)) : Place cols :=
  (labelledBlock cols (ps.get i)).get (j.cast (labelWidth C cols labels i))

theorem labelAt_modulus (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols)
    (i : Fin b) (j : Fin (C.widths.get i)) : (entry cols (labelAt C cols labels i j)).modulus = ps.get i+1 :=
  beq_iff_eq.mp (List.mem_filter.mp ((labelledBlock cols (ps.get i)).get_mem _)).2

theorem labelAt_column (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols)
    (i : Fin b) (j : Fin (C.widths.get i)) :
    ((C.columns i).1.get j) = columnModel (labelAt C cols labels i j).1 (ps.get i) (entry cols (labelAt C cols labels i j)) := by
  let col (t : Place cols) := columnModel t.1 (ps.get i) (entry cols t)
  have bind : ((C.columns i).1.toList)[j.val]? = ((labelledBlock cols (ps.get i)).map col)[j.val]? :=
    congrArg (fun s : List _ => s[j.val]?) (labels i)
  have left : j.val < (C.columns i).1.toList.length := by simpa only [Vector.length_toList] using j.isLt
  have right : j.val < ((labelledBlock cols (ps.get i)).map col).length := by simpa only [List.length_map,← labelWidth C cols labels i] using j.isLt
  rw [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,List.getElem_map] at bind
  exact Option.some.inj bind

theorem places_nodup (cols : Fin n → ChartData d) : (places cols).Nodup := by
  rw [places,List.nodup_flatMap]
  refine ⟨fun v _ => (List.nodup_finRange _).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) ,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj less
  apply List.disjoint_left.mpr
  intro t ht h
  obtain ⟨k,_,e⟩ := List.mem_map.mp ht
  obtain ⟨a,_,e'⟩ := List.mem_map.mp h
  have eqn := congrArg Sigma.fst (e.trans e'.symm)
  simp only [List.getElem_finRange] at eqn
  exact Nat.ne_of_lt less (congrArg Fin.val eqn)

structure Registered (ps : Vector Nat b) (d a : Nat) : Prop where
  prime : ∀ i, (ps.get i+1).Prime
  distinct : Function.Injective (fun i => ps.get i+1)
  scalar : ∀ i, Idempotent (sumOp (K := ZMod (ps.get i+1)) a)
  covers : ∀ p : Nat, p.Prime → p ≤ d → Idempotent (sumOp (K := ZMod p) a) → ∃ i, ps.get i+1 = p

theorem exists_registered (d a : Nat) : ∃ (b : Nat) (ps : Vector Nat b), Registered ps d a := by
  classical
  let good := (Finset.univ : Finset (Fin d)).filter fun i => (i.val+1).Prime ∧ Idempotent (sumOp (K := ZMod (i.val+1)) a)
  let e := (Fintype.equivFin ↥good).symm
  let ps := Vector.ofFn (fun i => (e i).val.val)
  have read i : ps.get i = (e i).val.val := get_ofFn _ _
  refine ⟨_,ps,⟨fun i => ?_,?_,fun i => ?_,?_⟩⟩
  · rw [read]; exact (Finset.mem_filter.mp (e i).property).2.1
  · intro i j h
    apply e.injective
    exact Subtype.ext (Fin.ext (by simpa only [read,Nat.add_right_cancel_iff] using h))
  · rw [read]; exact (Finset.mem_filter.mp (e i).property).2.2
  · intro p prime small idem
    have pos := prime.pos
    let i : Fin d := ⟨p-1,by omega⟩
    have eqn : i.val+1 = p := by change p-1+1=p; omega
    let g : ↥good := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eqn ▸ prime,eqn ▸ idem⟩⟩
    exact ⟨e.symm g,by rw [read,e.apply_symm_apply]; exact eqn⟩

theorem column_registered {w : Op (Fin d) a} {D : State n d} (dom : DomainsClosed (fun _ => w) D)
    (cols : Fin n → ChartData d) (ok : ∀ v, ChartExact w (fibre D v) (cols v))
    (idem : Idempotent w) (reg : Registered ps d a) (l : Place cols) :
    ∃ i, ps.get i+1 = (entry cols l).modulus := by
  let C := decode dom l.1 (cols l.1) (ok l.1)
  let f := C.coord l.2
  have eligible := (ok l.1).choose_spec.2.1 _ ((cols l.1).get_mem l.2)
  have card : (fibre D l.1).card ≤ d := by simpa only [Fintype.card_fin] using (fibre D l.1).card_le_univ
  apply reg.covers _ eligible.1 (eligible.2.1.trans card)
  change Idempotent (sumOp (K := ZMod f.p) a)
  intro z
  obtain ⟨u,rfl⟩ := f.onto z
  exact (f.law (fun _ => u)).symm.trans (congrArg f.read (Subtype.ext (idem u.val)))

abbrev ChartPlace (C : MixedChart n d ps) := (i : Fin b) × Fin (C.widths.get i)

theorem chart_bijective (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols)
    (distinct : Function.Injective (fun i => ps.get i+1)) (present : ∀ l : Place cols, ∃ i, ps.get i+1 = (entry cols l).modulus) :
    Function.Bijective (fun j : ChartPlace C => labelAt C cols labels j.1 j.2) := by
  constructor
  · rintro ⟨i,u⟩ ⟨j,v⟩ h
    have ij := distinct (((labelAt_modulus C cols labels i u).symm.trans (congrArg (fun t => (entry cols t).modulus) h)).trans
      (labelAt_modulus C cols labels j v))
    subst j
    have unique := List.nodup_iff_injective_get.mp ((places_nodup cols).filter (fun t => (entry cols t).modulus == ps.get i+1))
    have eqn := congrArg (fun j : Fin (labelledBlock cols (ps.get i)).length => j.val) (unique h)
    exact congrArg (Sigma.mk i) (Fin.ext eqn)
  · intro l
    obtain ⟨i,mod⟩ := present l
    have mem : l ∈ labelledBlock cols (ps.get i) := List.mem_filter.mpr ⟨mem_places _,beq_iff_eq.mpr mod.symm⟩
    let j := atIndex _ l mem
    exact ⟨⟨i,j.cast (labelWidth C cols labels i).symm⟩,get_atIndex _ l mem⟩

private theorem heap_sum [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (heap : ∀ x y z, f (x-y+z) = f x - f y + f z) (a : Nat) (base : (∑ _ : Fin a, f 0) = f 0) (xs : Fin a → X) :
    f (∑ i, xs i) = ∑ i, f (xs i) := by
  let g : X →+ Y :=
    { toFun := fun x => f x - f 0
      map_zero' := sub_self _
      map_add' := fun x y => by have h := heap x 0 y; rw [sub_zero] at h; rw [h]; abel }
  have eqn := map_sum g xs Finset.univ
  change f (∑ i, xs i) - f 0 = ∑ i, (f (xs i) - f 0) at eqn
  rw [Finset.sum_sub_distrib,base] at eqn
  exact sub_left_inj.mp eqn


structure ChartIndex (C : MixedChart n d ps) (cols : Fin n → ChartData d) where
  index : ChartPlace C ≃ Place cols
  modulus : ∀ j, ps.get j.1+1 = (entry cols (index j)).modulus
  column : ∀ j, ((C.columns j.1).1.get j.2) = columnModel (index j).1 (ps.get j.1) (entry cols (index j))

noncomputable def chartIndex (C : MixedChart n d ps) (cols : Fin n → ChartData d) (labels : ChartLabels C cols)
    (reg : Registered ps d a) (present : ∀ l : Place cols, ∃ i, ps.get i+1 = (entry cols l).modulus) : ChartIndex C cols where
  index := Equiv.ofBijective _ (chart_bijective C cols labels reg.distinct present)
  modulus j := (labelAt_modulus C cols labels j.1 j.2).symm
  column j := labelAt_column C cols labels j.1 j.2

variable {C : MixedChart n d ps} {cols : Fin n → ChartData d} {width : Vector Nat b}

theorem ChartIndex.back_modulus (L : ChartIndex C cols) (l : Place cols) :
    ps.get (L.index.symm l).1+1 = (entry cols l).modulus :=
  (L.modulus (L.index.symm l)).trans (congrArg (fun t => (entry cols t).modulus) (L.index.apply_symm_apply l))

theorem ChartIndex.values_at (L : ChartIndex C cols) (s : Fin n → Fin d) (j : ChartPlace C) :
    allValues C.scalars s j.1 j.2 = ((entry cols (L.index j)).residues.get (s (L.index j).1) : Nat) := by
  change ((C.columns j.1).1.get j.2).digits.get (s ((C.columns j.1).1.get j.2).variableIndex) = _
  rw [L.column j]
  exact get_ofFn _ _

noncomputable def ChartIndex.eval [∀ i, _root_.Fact (ps.get i+1).Prime] (L : ChartIndex C cols)
    (H : CutHistory ps.get C.widths width) (x : PolyMixed.Space (fun i => ps.get i+1) width.get) (l : Place cols) :=
  ZMod.ringEquivCongr (L.back_modulus l) (H.map x (L.index.symm l).1 (L.index.symm l).2)

noncomputable def ChartIndex.parameters [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) a} {D : State n d}
    (L : ChartIndex C cols) (reg : Registered ps d a) (dom : DomainsClosed (fun _ => w) D)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (H : CutHistory ps.get C.widths width) : Parameters w D where
  closed := dom
  chart v := decode dom v (cols v) (ok v)
  minimal v := decode_minimal dom v (cols v) (ok v)
  blocks := b
  p i := ps.get i+1
  prime := reg.prime
  distinct := reg.distinct
  dim := width.get
  eval x v j := L.eval H x ⟨v,j⟩
  hom xs v j := by
    let place : Place cols := ⟨v,j⟩
    let k := L.index.symm place
    let f (x : PolyMixed.Space (fun i => ps.get i+1) width.get) := H.map x k.1 k.2
    have addHeap (x y z) : f (x-y+z) = f x - f y + f z := by
      rw [show f (x-y+z) = _ from congrFun (congrFun (H.map_heap x y z) k.1) k.2]; rfl
    have sum := heap_sum f addHeap a (reg.scalar k.1 _) xs
    have eqn : (fun i j => ∑ r, xs r i j) = ∑ r, xs r := by funext i j; simp only [Finset.sum_apply]
    change L.eval H (fun i j => ∑ r, xs r i j) place = ∑ r, L.eval H (xs r) place
    rw [eqn]
    exact (congrArg (ZMod.ringEquivCongr (L.back_modulus place)) sum).trans (map_sum ..)

theorem ChartIndex.samples_iff [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) a} {D : State n d}
    (L : ChartIndex C cols) (dom : DomainsClosed (fun _ => w) D) (ok : ∀ v, ChartExact w (fibre D v) (cols v))
    (H : CutHistory ps.get C.widths width) (s : DomainAssignment D) (x : PolyMixed.Space (fun i => ps.get i+1) width.get) :
    (∀ v, (decode dom v (cols v) (ok v)).read (s v) = fun j => L.eval H x ⟨v,j⟩) ↔ allValues C.scalars s.values = H.map x := by
  have one (l : Place cols) :
      (decode dom l.1 (cols l.1) (ok l.1)).read (s l.1) l.2 = L.eval H x l ↔
        allValues C.scalars s.values (L.index.symm l).1 (L.index.symm l).2 = H.map x (L.index.symm l).1 (L.index.symm l).2 := by
    let k := L.index.symm l
    let f := ZMod.ringEquivCongr (L.back_modulus l)
    have read : f (allValues C.scalars s.values k.1 k.2) = (decode dom l.1 (cols l.1) (ok l.1)).read (s l.1) l.2 := by
      rw [L.values_at s.values k,map_natCast]
      rw [show L.index k = l from L.index.apply_symm_apply l]
      rfl
    exact (congrArg (fun y => y = L.eval H x l) read.symm).to_iff.trans f.injective.eq_iff
  constructor
  · intro h
    funext i j
    let k : ChartPlace C := ⟨i,j⟩
    have eqn := (one (L.index k)).mp (congrFun (h _) _)
    let test (j : ChartPlace C) := allValues C.scalars s.values j.1 j.2 = H.map x j.1 j.2
    exact (congrArg test (L.index.symm_apply_apply k)).mp eqn
  · intro h v
    funext j
    let l : Place cols := ⟨v,j⟩
    exact (one l).mpr (congrFun (congrFun h (L.index.symm l).1) (L.index.symm l).2)

theorem ChartIndex.lifts_iff [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) a} {D : State n d}
    (L : ChartIndex C cols) (reg : Registered ps d a) (dom : DomainsClosed (fun _ => w) D)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (H : CutHistory ps.get C.widths width)
    (qs : Input n d) (x : PolyMixed.Space (fun i => ps.get i+1) width.get) :
    (L.parameters reg dom ok H).Lifts qs x ↔ H.map x ∈ solutionImage C.scalars qs D := by
  constructor
  · rintro ⟨s,rows,eqn⟩
    exact ⟨s.values,⟨fun v => (s v).property,rows⟩,(L.samples_iff dom ok H s x).mp eqn⟩
  · rintro ⟨s,⟨mem,rows⟩,eqn⟩
    let assignment : DomainAssignment D := fun v => ⟨s v,mem v⟩
    exact ⟨assignment,rows,(L.samples_iff dom ok H assignment x).mpr eqn⟩


theorem ChartIndex.initial_dimension [∀ i, _root_.Fact (ps.get i+1).Prime]
    {w : Op (Fin d) a} {D : State n d} (L : ChartIndex C cols) (dom : DomainsClosed (fun _ => w) D)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) : (∑ i, C.widths.get i) ≤ n*d.log2 := by
  have count := Fintype.card_congr L.index
  change Fintype.card ((i : Fin b) × Fin (C.widths.get i)) = Fintype.card ((v : Fin n) × Fin (cols v).length) at count
  simp only [Fintype.card_sigma,Fintype.card_fin] at count
  have width := initial_dimension_log dom cols ok
  change (∑ i, (group cols i).length) ≤ _ at width
  rw [group_count] at width
  simpa only [count,places,List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn,List.length_map,List.length_finRange,List.length_ofFn] using width

theorem ChartIndex.linked_law [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) a}
    (C : MixedChart n d ps) (L : ChartIndex C cols) (q : Frame n d) (reg : Registered ps d a)
    (dom : DomainsClosed (fun _ => w) (domainSet q.dom)) (chart : ∀ v, ChartExact w (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ok : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width)
    (pre : Premises (L.parameters reg dom chart H) (network q.rows)) (child : Frame n d → Prim Bool)
    (correct : ∀ u, (child {q with dom := (C.pin q.dom u).1}).1 = true ↔ Sat (network q.rows) (domainSet (C.pin q.dom u).1))
    (t : ProductPoint ps.get width.get) (miss : H.map t.value ∉ solutionImage C.scalars (network q.rows) (domainSet q.dom)) :
    match (C.linkedCut F H child q t).1 with
    | none => ∀ y, H.map y ∉ solutionImage C.scalars (network q.rows) (domainSet q.dom)
    | some c => (∀ y, (∃ x, c.map x = y) ↔ H.map y ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)) ∧
        (∑ i, c.widths.get i) < ∑ i, width.get i := by
  classical
  let P := L.parameters reg dom chart H
  let good (x : PolyMixed.Space (fun i => ps.get i+1) width.get) := H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  let test x := decide (good x)
  have spec x : test x = true ↔ good x := decide_eq_true_iff
  have agree x : (C.test F H child q x).1 = test x.value := Bool.eq_iff_iff.mpr ((C.test_spec F ok H child q correct x).trans (spec _).symm)
  have lifts x : P.Lifts (network q.rows) x ↔ good x := L.lifts_iff reg dom chart H _ x
  have solve := C.linkedCut_spec F ok H child q test agree reg.distinct t (Bool.eq_false_iff.mpr (fun yes => miss ((spec _).mp yes)))
  have shape := (Phase12Assembly.linearWeakeningLaw w).fibres P (network q.rows) pre
  rcases shape with empty | full | ⟨p,prime,f,rhs,onto,eqn⟩
  · specialize solve (Or.inl (fun x => Bool.eq_false_iff.mpr (fun yes => empty x ((lifts x).mpr ((spec x).mp yes)))))
    cases result : (C.linkedCut F H child q t).1 with
    | none => exact fun x => fun h => empty x ((lifts x).mpr h)
    | some c => rw [result] at solve; exact ⟨fun y => (solve.1 y).trans (spec y),solve.2⟩
  · exact (miss ((lifts _).mp (full _))).elim
  · specialize solve (Or.inr ⟨p,prime,f,rhs,onto,fun x => (spec x).trans ((lifts x).symm.trans (eqn x))⟩)
    cases result : (C.linkedCut F H child q t).1 with
    | none => rw [result] at solve; exact fun x h => Bool.noConfusion ((solve x).symm.trans ((spec x).mpr h))
    | some c => rw [result] at solve; exact ⟨fun y => (solve.1 y).trans (spec y),solve.2⟩


namespace Crucial

variable {rows : Vector (Constraint n d) m}

def occurrence (rows : Vector (Constraint n d) m) : Fin m ≃ Fin (network rows).length :=
  finCongr (by simp [network])

theorem occurrence_table (i : Fin m) : (network rows).get (occurrence rows i) = (rows.get i).table := by
  simp [network,occurrence,List.get_eq_getElem]
  rfl

abbrev SourceClause (rows : Vector (Constraint n d) m) := (i : Fin m) × Finset (Tuple (Fin d) (rows.get i).arity)

def PoolRow.key (u : PoolRow rows) : SourceClause rows := ⟨u.origin,relation u.tuples⟩

def clauseEquiv (rows : Vector (Constraint n d) m) : SourceClause rows ≃ PolyWeakening.Clause (network rows) :=
  Equiv.sigmaCongr (occurrence rows) (fun i => Equiv.cast (congrArg (fun t : Table (Fin n) (Fin d) => Finset (Tuple (Fin d) t.arity)) (occurrence_table i).symm))

theorem clauseEquiv_table (i : Fin m) (U : Finset (Tuple (Fin d) (rows.get i).arity)) :
    PolyWeakening.tableOf (clauseEquiv rows ⟨i,U⟩) = PolyWeakening.withRows (rows.get i).table U := by
  let q := (rows.get i).table
  have transport (t : Table (Fin n) (Fin d)) (h : q = t) :
      PolyWeakening.withRows t (cast (congrArg (fun z : Table (Fin n) (Fin d) => Finset (Tuple (Fin d) z.arity)) h) U) =
      PolyWeakening.withRows q U := by cases h; rfl
  exact transport _ (occurrence_table i).symm

theorem PoolRow.materialize_table (u : PoolRow rows) :
    u.materialize.1.table = PolyWeakening.tableOf (clauseEquiv rows u.key) := by
  rw [PoolRow.key,clauseEquiv_table]; rfl

def physicalKeys (pool : Vector (PoolRow rows) N) (mask : Vector Bool N) :=
  (StoredGaussian.selected mask).image (fun i => clauseEquiv rows (pool.get i).key)

theorem mem_ordered {α : Type} [Encodable α] (s : Finset α) (x : α) :
    x ∈ PolyWeakening.ordered s ↔ x ∈ s := by simp [PolyWeakening.ordered]

theorem keys_complete (w : Op (Fin d) a) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (arity : ∀ i, (rows.get i).arity ≤ k) :
    let V := (makePool (prepareWeakening w k) rows D arity).1
    physicalKeys V.data (allActive V.count).1 = PolyWeakening.pool w (domainSet D) (network rows) := by
  intro V
  rw [physicalKeys,allActive_set]
  have image (c : PolyWeakening.Clause (network rows)) :
      c ∈ Finset.univ.image (fun i => clauseEquiv rows (V.data.get i).key) ↔
      ∃ u ∈ V.data.toList, clauseEquiv rows u.key = c := by
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨V.data.get i,List.mem_iff_get.mpr ⟨⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩,rfl⟩,rfl⟩
    · rintro ⟨u,mem,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
      exact ⟨⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩,rfl⟩
  have localSet (i : Fin m) (U : Finset (Tuple (Fin d) (rows.get i).arity)) :
      (∃ ts ∈ (localChoices (prepareWeakening w k) (rows.get i) D (arity i)).1, relation ts = U) ↔
      U ∈ insert ((rows.get i).table.rows.filter ((rows.get i).table.Valid (domainSet D))) (PolyWeakening.supersets w (domainSet D) (rows.get i).table) := by
    rw [← List.mem_map,localChoices_value]
    let base := (rows.get i).table.rows.filter ((rows.get i).table.Valid (domainSet D))
    let strict := PolyWeakening.supersets w (domainSet D) (rows.get i).table
    have one : U ∈ PolyWeakening.ordered strict ↔ U ∈ strict := mem_ordered strict U
    exact List.mem_cons.trans ((or_congr Iff.rfl one).trans (Finset.mem_insert (a := U)).symm)
  have atomic (i : Fin m) (U : Finset (Tuple (Fin d) (rows.get i).arity)) :
      clauseEquiv rows ⟨i,U⟩ ∈ PolyWeakening.pool w (domainSet D) (network rows) ↔
        U ∈ insert ((rows.get i).table.rows.filter ((rows.get i).table.Valid (domainSet D))) (PolyWeakening.supersets w (domainSet D) (rows.get i).table) := by
    unfold PolyWeakening.pool
    let orig := (rows.get i).table
    let atRow (q : Table (Fin n) (Fin d)) := insert (q.rows.filter (q.Valid (domainSet D))) (PolyWeakening.supersets w (domainSet D) q)
    have indexed (idx : Fin (network rows).length) (u : Finset (Tuple (Fin d) ((network rows).get idx).arity)) :
        Sigma.mk idx u ∈ Finset.univ.biUnion (fun j => (atRow ((network rows).get j)).image (Sigma.mk j)) ↔ u ∈ atRow ((network rows).get idx) := by
      constructor
      · intro mem
        obtain ⟨j,_,inside⟩ := Finset.mem_biUnion.mp mem
        obtain ⟨v,h,eqn⟩ := Finset.mem_image.mp inside
        have ij : j = idx := congrArg Sigma.fst eqn
        subst j
        exact (eq_of_heq (Sigma.mk.inj eqn).2) ▸ h
      · intro h
        exact Finset.mem_biUnion.mpr ⟨idx,Finset.mem_univ _,Finset.mem_image.mpr ⟨u,h,rfl⟩⟩
    change Sigma.mk (occurrence rows i) _ ∈ _ ↔ _
    apply (indexed (occurrence rows i) _).trans
    have transfer (q : Table (Fin n) (Fin d)) (e : orig = q) :
        cast (congrArg (fun t : Table (Fin n) (Fin d) => Finset (Tuple (Fin d) t.arity)) e) U ∈ atRow q ↔ U ∈ atRow orig := by cases e; rfl
    exact transfer _ (occurrence_table i).symm
  ext c
  obtain ⟨⟨i,U⟩,rfl⟩ := (clauseEquiv rows).surjective c
  rw [image,atomic,← localSet]
  change (∃ u ∈ (makePool _ _ _ _).1.data.toList, _) ↔ _
  rw [poolList]
  constructor
  · rintro ⟨u,mem,eqn⟩
    obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨ts,h,rfl⟩ := List.mem_map.mp hit
    have same := (clauseEquiv rows).injective eqn
    have ji := congrArg Sigma.fst same
    change j = i at ji
    subst j
    exact ⟨ts,h,eq_of_heq (Sigma.mk.inj same).2⟩
  · rintro ⟨ts,h,rfl⟩
    exact ⟨⟨i,ts⟩,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨ts,h,rfl⟩⟩,rfl⟩


/-- The two entries have the same input occurrence and strictly nested tables. -/
def Below {qs : Input n d} (u v : PolyWeakening.Clause qs) : Prop :=
  ∃ U, u = Sigma.mk v.1 U ∧ U ⊂ v.2

theorem below_same {qs : Input n d} (i : Fin qs.length) (U V : Finset (Tuple (Fin d) (qs.get i).arity)) :
    Below (qs := qs) ⟨i,U⟩ ⟨i,V⟩ ↔ U ⊂ V :=
  ⟨fun ⟨_,eqn,sub⟩ => (eq_of_heq (Sigma.mk.inj eqn).2) ▸ sub, fun s => ⟨U,rfl,s⟩⟩

theorem PoolRow.stronger_key (u v : PoolRow rows) :
    (u.stronger v).1 = true ↔ Below (clauseEquiv rows u.key) (clauseEquiv rows v.key) := by
  rw [PoolRow.stronger_spec]
  obtain ⟨i,us⟩ := u
  obtain ⟨j,vs⟩ := v
  by_cases same : i = j
  · subst j
    let q := (rows.get i).table
    let val (t : Table (Fin n) (Fin d)) := Finset (Tuple (Fin d) t.arity)
    have changeTables (t : Table (Fin n) (Fin d)) (eqn : q = t) :
        (cast (congrArg val eqn) (relation us) ⊂ cast (congrArg val eqn) (relation vs)) ↔ relation us ⊂ relation vs := by cases eqn; rfl
    change (∃ h : i = i, _) ↔ Below (qs := network rows) ⟨occurrence rows i,_⟩ ⟨occurrence rows i,_⟩
    apply Iff.trans _ ((below_same (qs := network rows) (occurrence rows i) _ _).trans (changeTables _ (occurrence_table i).symm)).symm
    exact ⟨fun ⟨_,s⟩ => s,fun s => ⟨rfl,s⟩⟩
  · constructor
    · rintro ⟨e,_⟩; exact (same e).elim
    · rintro ⟨_,eqn,_⟩
      exact (same ((occurrence rows).injective (congrArg Sigma.fst eqn))).elim

theorem minimal_below {qs : Input n d} (M : Finset (PolyWeakening.Clause qs)) (u : PolyWeakening.Clause qs) :
    PolyWeakening.minimal M u = true ↔ ∀ a ∈ M, ¬ Below a u := by
  rw [PolyWeakening.minimal,decide_eq_true_iff]
  exact ⟨fun no _ mem ⟨U,e,s⟩ => no U (e ▸ mem) s,
    fun no U mem s => no _ mem ⟨U,rfl,s⟩⟩

def keyAt (pool : Vector (PoolRow rows) N) (i : Fin N) := clauseEquiv rows (pool.get i).key

theorem minimal_key (pool : Vector (PoolRow rows) N) (A : Vector Bool N) (i : Fin N) :
    (minimal (strongerAt pool) A i).1 = true ↔ PolyWeakening.minimal (physicalKeys pool A) (keyAt pool i) = true := by
  rw [minimal_spec,minimal_below]
  change (∀ j ∈ StoredGaussian.selected A, ((pool.get j).stronger (pool.get i)).1 ≠ true) ↔ _
  exact ⟨fun no _ mem => by obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp mem; exact fun below => no j h ((PoolRow.stronger_key ..).mpr below),
    fun no j h val => no (keyAt pool j) (Finset.mem_image_of_mem _ h) ((PoolRow.stronger_key ..).mp val)⟩

theorem keys_upward (pool : Vector (PoolRow rows) N) (A : Vector Bool N) (up : Upward (strongerAt pool) A) :
    PolyWeakening.Upward (physicalKeys pool (allActive N).1) (physicalKeys pool A) := by
  intro i U V active available sub
  by_cases eqn : U = V
  · exact eqn ▸ active
  · obtain ⟨j,hj,jv⟩ := Finset.mem_image.mp available
    obtain ⟨l,hl,lu⟩ := Finset.mem_image.mp active
    have below : Below (keyAt pool l) (keyAt pool j) := by
      change Below (clauseEquiv rows (pool.get l).key) (clauseEquiv rows (pool.get j).key)
      rw [lu,jv]; exact (below_same ..).mpr (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eqn⟩)
    exact Finset.mem_image.mpr ⟨j,up l hl j ((PoolRow.stronger_key ..).mpr below),jv⟩

theorem nodup_ordered {α : Type} [Encodable α] (s : Finset α) : (PolyWeakening.ordered s).Nodup := by
  simp [PolyWeakening.ordered]

theorem pool_keys_injective (w : Op (Fin d) a) (rows : Vector (Constraint n d) m) (D : Board n d Bool)
    (arity : ∀ i, (rows.get i).arity ≤ k) :
    let V := (makePool (prepareWeakening w k) rows D arity).1
    Function.Injective (keyAt V.data) := by
  intro V
  let getKeys := V.data.toList.map PoolRow.key
  have localUnique (i : Fin m) : ((localChoices (prepareWeakening w k) (rows.get i) D (arity i)).1.map relation).Nodup := by
    rw [localChoices_value]
    apply List.nodup_cons.mpr
    refine ⟨?_,nodup_ordered _⟩
    intro mem
    obtain ⟨t,inBase,miss⟩ := ((PolyWeakening.all_supersets ..).mp ((mem_ordered ..).mp mem)).2.2.1
    exact miss (Finset.mem_filter.mp inBase).1
  let byRow (i : Fin m) := ((localChoices (prepareWeakening w k) (rows.get i) D (arity i)).1.map relation).map (Sigma.mk i : _ → SourceClause rows)
  have parts : getKeys = (List.finRange m).flatMap byRow := by
    dsimp only [getKeys,V]
    rw [poolList,List.map_flatMap]
    apply List.flatMap_congr; intro i _
    simp only [byRow,List.map_map]; rfl
  have nd : getKeys.Nodup := by
    rw [parts,List.nodup_flatMap]
    refine ⟨fun i _ => (localUnique i).map (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),?_⟩
    apply (List.nodup_finRange m).imp
    intro i j ne x hi hj
    obtain ⟨_,_,e⟩ := List.mem_map.mp hi
    obtain ⟨_,_,f⟩ := List.mem_map.mp hj
    exact ne (congrArg Sigma.fst (e.trans f.symm))
  intro i j eqn
  have same : (V.data.get i).key = (V.data.get j).key := (clauseEquiv rows).injective eqn
  let idx (i : Fin V.count) : Fin getKeys.length := ⟨i.val,by simp [getKeys]⟩
  have one (i : Fin V.count) : getKeys.get (idx i) = (V.data.get i).key := by
    simp [getKeys,idx,List.get_eq_getElem,Vector.get]
  have ij := List.nodup_iff_injective_get.mp nd (((one i).trans same).trans (one j).symm)
  exact Fin.ext (congrArg (fun z : Fin getKeys.length => z.val) ij)

theorem keys_without (pool : Vector (PoolRow rows) N) (inj : Function.Injective (keyAt pool))
    (A : Vector Bool N) (i : Fin N) :
    physicalKeys pool (without A i).1 = (physicalKeys pool A).erase (keyAt pool i) := by
  unfold physicalKeys; rw [without_set]; exact Finset.image_erase inj _ _

theorem keep_spec (pool : Vector (PoolRow rows) N) (A : Vector Bool N) (i : Fin N) :
    (keep (strongerAt pool) A i).1 = true ↔ i ∈ StoredGaussian.selected A ∧
      PolyWeakening.minimal (physicalKeys pool A) (keyAt pool i) = true := by
  rw [keep,Prim.both_spec,minimal_key]
  simp [StoredGaussian.selected,Prim.read,Vector.get]

theorem frontier_keys_perm (pool : Vector (PoolRow rows) N) (inj : Function.Injective (keyAt pool))
    (A : Vector Bool N) :
    (((List.finRange N).filter (fun i => (keep (strongerAt pool) A i).1)).map (keyAt pool)).Perm
      (PolyWeakening.frontier (physicalKeys pool A)) := by
  apply (List.perm_ext_iff_of_nodup (((List.nodup_finRange N).filter _).map inj) (nodup_ordered _)).mpr
  intro c
  rw [List.mem_map,mem_ordered,Finset.mem_filter]
  constructor
  · rintro ⟨i,mem,rfl⟩
    obtain ⟨h,ok⟩ := (keep_spec pool A i).mp (List.mem_filter.mp mem).2
    exact ⟨Finset.mem_image_of_mem _ h,ok⟩
  · rintro ⟨mem,ok⟩
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp mem
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,(keep_spec ..).mpr ⟨h,ok⟩⟩,rfl⟩

theorem frontier_perm (pool : Vector (PoolRow rows) N) (inj : Function.Injective (keyAt pool)) (A : Vector Bool N) :
    (network (frontier pool (List.finRange N) A).1.data).Perm (PolyWeakening.network (physicalKeys pool A)) := by
  rw [network_toList,frontier_value]
  have p := (frontier_keys_perm pool inj A).map PolyWeakening.tableOf
  simpa only [List.map_map,Function.comp_def,keyAt,← PoolRow.materialize_table,PolyWeakening.network] using p

end Crucial

open PolySolve PolyCheckTuple PolyLaws.Parameters

namespace Crucial

theorem rows_perm {X Y : Input n d} (perm : X.Perm Y) (s : Fin n → Fin d) :
    (∀ r, (listNetwork X r).Satisfied s) ↔ ∀ r, (listNetwork Y r).Satisfied s := by
  have loc (Q : Input n d) : (∀ r, (listNetwork Q r).Satisfied s) ↔ ∀ q ∈ Q, q.Satisfied s := by
    constructor
    · intro all q h; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h; exact all i
    · intro all i; exact all _ (Q.get_mem i)
  rw [loc X,loc Y]
  exact ⟨fun all q h => all q (perm.mem_iff.mpr h),fun all q h => all q (perm.mem_iff.mp h)⟩

theorem lifts_perm {w : Op (Fin d) a} {D : State n d} (P : Parameters w D) {X Y : Input n d}
    (perm : X.Perm Y) (x) : P.Lifts X x ↔ P.Lifts Y x :=
  exists_congr fun s => and_congr_left' (rows_perm perm s.values)

theorem single_perm {X Y : Input n d} (p : X.Perm Y) (w : Op (Fin d) a) (D : State n d) (r : Fin X.length) :
    ∃ j : Fin Y.length, (PolyWeakening.single w D X r).Perm (PolyWeakening.single w D Y j) := by
  obtain ⟨j,eqn⟩ := List.mem_iff_get.mp (p.mem_iff.mp (X.get_mem r))
  have same : X[r.val]? = Y[j.val]? := by
    rw [List.getElem?_eq_getElem r.isLt,List.getElem?_eq_getElem j.isLt]; exact congrArg some eqn.symm
  have erase := (List.perm_eraseIdx_of_getElem?_eq same).mpr p
  let normal (Q : Input n d) (u : Fin Q.length) := Q.eraseIdx u.val ++ PolyWeakening.alternatives w D (Q.get u)
  have place (Q : Input n d) (u : Fin Q.length) : (PolyWeakening.single w D Q u).Perm (normal Q u) := by
    unfold PolyWeakening.single normal
    rw [List.eraseIdx_eq_take_drop_succ,List.append_assoc,List.append_assoc]
    exact (List.perm_append_comm).append_left _
  exact ⟨j,(place X r).trans ((show (normal X r).Perm (normal Y j) by
    unfold normal; rw [eqn]; exact erase.append_right _).trans (place Y j).symm)⟩

theorem keys_subset (pool : Vector (PoolRow rows) N) (A : Vector Bool N) :
    physicalKeys pool A ⊆ physicalKeys pool (allActive N).1 := by
  unfold physicalKeys; rw [allActive_set]; exact Finset.image_mono _ (Finset.subset_univ _)

/-- A terminal stored mask yields every one-row replacement, in the original
order of the emitted physical frontier, even if some tables repeat. -/
theorem single_coverage {w : Op (Fin d) a} (D : State n d) (P : Parameters w D)
    {rows : Vector (Constraint n d) m} (pool : Vector (PoolRow rows) N)
    (inj : Function.Injective (keyAt pool))
    (all : physicalKeys pool (allActive N).1 = PolyWeakening.pool w D (network rows))
    (cover : Vector Bool N → Prim Bool)
    (spec : ∀ A, (cover A).1 = true ↔ ∀ x, P.Lifts (network (frontier pool (List.finRange N) A).1.data) x)
    (initial : (cover (allActive N).1).1 = false) :
    let A := (selectCore pool (List.finRange N) cover).1
    let W := network (frontier pool (List.finRange N) A).1.data
    (cover A).1 = false ∧ ∀ r x, P.Lifts (PolyWeakening.single w D W r) x := by
  intro A W
  obtain ⟨reject,up,critical⟩ := selectCore_spec pool (List.finRange N) List.mem_finRange cover initial
  refine ⟨reject,fun r x => ?_⟩
  let M := physicalKeys pool A
  have within : M ⊆ PolyWeakening.pool w D (network rows) := all ▸ keys_subset pool A
  have closed : PolyWeakening.Upward (PolyWeakening.pool w D (network rows)) M := all ▸ keys_upward pool A up
  obtain ⟨j,same⟩ := single_perm (frontier_perm pool inj A) w D r
  obtain ⟨c,hc,mc,each⟩ := PolyWeakening.erase_implies_single within closed j
  obtain ⟨i,hi,eqn⟩ := Finset.mem_image.mp hc
  have eqkey : keyAt pool i = c := eqn
  have minI := (minimal_key pool A i).mpr (eqkey ▸ mc)
  have lift := (spec _).mp (critical i hi minI) x
  have canonical := (lifts_perm P (frontier_perm pool inj (without A i).1) x).mp lift
  rw [keys_without pool inj,eqkey] at canonical
  obtain ⟨s,sol,label⟩ := canonical
  exact (lifts_perm P same x).mpr ⟨s,each s.values ((PolyWeakening.network_spec ..).mp sol),label⟩

theorem covers_parameters [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (C : MixedChart n d ps) (F : ProductFields ps.get) (exactF : ∀ i, (F.field i).1.Exact)
    (L : ChartIndex C cols) (reg : Registered ps d (a+2)) (q : Frame n d)
    (dom : DomainsClosed (fun _ => w) (domainSet q.dom)) (chart : ∀ v, ChartExact w (fibre (domainSet q.dom) v) (cols v))
    (H : CutHistory ps.get C.widths width) (child : Frame n d → Prim Bool)
    (pool : Vector (PoolRow q.rows) N) (A : Vector Bool N)
    (closed : ClosedInput w (network (frontier pool (List.finRange N) A).1.data))
    (correct : ∀ x, let W := (frontier pool (List.finRange N) A).1
      (child ⟨W.count,W.data,(C.pin q.dom x).1⟩).1 = true ↔ Sat (network W.data) (domainSet (C.pin q.dom x).1)) :
    let P := L.parameters reg dom chart H
    (covers C F H child q pool (List.finRange N) (parameterProbes ps width).1 A).1 = true ↔
      ∀ x, P.Lifts (network (frontier pool (List.finRange N) A).1.data) x := by
  classical
  intro P
  let W := network (frontier pool (List.finRange N) A).1.data
  let test (x : PolyMixed.Space (fun i => ps.get i+1) width.get) := decide (P.Lifts W x)
  have yes x : test x = true ↔ P.Lifts W x := decide_eq_true_iff
  let points := (parameterProbes ps width).1
  rw [covers_spec C F exactF H child q pool _ points A correct]
  have one x : H.map x ∈ solutionImage C.scalars W (domainSet q.dom) ↔ test x = true :=
    (L.lifts_iff reg dom chart H W x).symm.trans (yes x).symm
  have heap : HeapClosed {x | test x = true} := by
    have sets : {x | test x = true} = {x | P.Lifts W x} := Set.ext yes
    rw [sets]; exact PolyWeakening.lift_heap P (space_idem P reg.scalar) W closed
  apply Iff.trans _ ((PolyMixed.no_miss_iff test heap).trans (forall_congr' yes))
  rw [PolyMixed.firstMiss,List.find?_eq_none,← parameterProbes_value ps width]
  simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  constructor
  · intro h y hy no; have t := (one y.value).mp (h y hy); simp [t] at no
  · intro h y hy; apply (one y.value).mpr; have t := h y hy; simpa using t

end Crucial

theorem ChartIndex.variable (L : ChartIndex C cols) (k : ChartPlace C) :
    (C.scalars k.1 k.2).variableIndex = (L.index k).1 := by
  change ((C.columns k.1).1.get k.2).variableIndex = _
  rw [L.column k]; rfl

theorem ChartIndex.digit (L : ChartIndex C cols) (l : Place cols) (a : Fin d) :
    ZMod.ringEquivCongr (L.back_modulus l) ((C.scalars (L.index.symm l).1 (L.index.symm l).2).read a) =
      ((entry cols l).residues.get a : Nat) := by
  let k := L.index.symm l
  have val := L.values_at (fun _ => a) k
  change (C.scalars k.1 k.2).read a = ((entry cols (L.index k)).residues.get a : Nat) at val
  rw [val,map_natCast,show L.index k = l from L.index.apply_symm_apply _]

theorem ChartIndex.pin_eq [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) a} (L : ChartIndex C cols)
    (reg : Registered ps d a) (D : Board n d Bool) (dom : DomainsClosed (fun _ => w) (domainSet D))
    (chart : ∀ v, ChartExact w (fibre (domainSet D) v) (cols v))
    (x : ProductPoint ps.get C.widths.get) :
    domainSet (C.pin D x).1 = (L.parameters reg dom chart .initial).pin x.value := by
  let P := L.parameters reg dom chart (.initial : CutHistory ps.get C.widths C.widths)
  ext ⟨v,a⟩
  rw [C.pin_mem,show (v,a) ∈ (L.parameters reg dom chart .initial).pin x.value ↔ _ from P.mem_pin x.value v a]
  change (_ ∧ _) ↔ ∃ h : (v,a) ∈ domainSet D, (decode dom v (cols v) (chart v)).read ⟨a,h⟩ = fun j => L.eval .initial x.value ⟨v,j⟩
  have atSlot (l : Place cols) : ((entry cols l).residues.get a : ZMod (entry cols l).modulus) = L.eval .initial x.value l ↔
      (C.scalars (L.index.symm l).1 (L.index.symm l).2).read a = x.value (L.index.symm l).1 (L.index.symm l).2 := by
    rw [← L.digit l a]
    exact (ZMod.ringEquivCongr (L.back_modulus l)).injective.eq_iff
  constructor
  · rintro ⟨h,ok⟩
    refine ⟨h,funext fun j => (atSlot ⟨v,j⟩).mpr (ok _ _ ?_)⟩
    exact (L.variable (L.index.symm ⟨v,j⟩)).trans (congrArg Sigma.fst (L.index.apply_symm_apply ⟨v,j⟩))
  · rintro ⟨h,eqn⟩
    refine ⟨h,fun i j atVar => ?_⟩
    let k : ChartPlace C := ⟨i,j⟩
    let l := L.index k
    have matchV : l.1 = v := (L.variable k).symm.trans atVar
    have coord (q : Place cols) (hq : q.1 = v) : ((entry cols q).residues.get a : ZMod (entry cols q).modulus) =
        L.eval .initial x.value q := by
      obtain ⟨t,r⟩ := q; change t = v at hq; subst t
      exact congrFun eqn r
    let good (k : ChartPlace C) := (C.scalars k.1 k.2).read a = x.value k.1 k.2
    exact (congrArg good (L.index.symm_apply_apply k)).mp ((atSlot l).mp (coord l matchV))

theorem ChartIndex.pin_query [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (L : ChartIndex C cols) (reg : Registered ps d (a+2)) (D : Board n d Bool)
    (dom : DomainsClosed (fun _ => w) (domainSet D)) (chart : ∀ v, ChartExact w (fibre (domainSet D) v) (cols v))
    (hw : Idempotent w) {tab} (book : ValidTable w tab) (skip : pick (domainSet D) tab = none)
    (big : 1 < largest (domainSet D)) (qs Q : Input n d) (sub : Subsolver n d)
    (ok : ChildCorrect sub w k lim) (room : recursionRank k qs (domainSet D) ≤ lim)
    (bound : PolyWeakening.ArityBound k Q) (closed : ClosedInput w Q) (x : ProductPoint ps.get C.widths.get) :
    sub Q (domainSet (C.pin D x).1) = true ↔ Sat Q (domainSet (C.pin D x).1) := by
  rw [L.pin_eq reg D dom chart]
  let P := L.parameters reg dom chart (.initial : CutHistory ps.get C.widths C.widths)
  exact ok Q _ bound closed (quotient_closed P hw x.value) (Or.inr
    ((rank_drop_domain (qs := qs) bound (by omega) (quotient_cap P book skip big (largest_cap _) x.value)).trans_le room))

theorem ChartIndex.image_heap [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (L : ChartIndex C cols) (reg : Registered ps d (a+2)) {D : State n d}
    (dom : DomainsClosed (fun _ => w) D) (chart : ∀ v, ChartExact w (fibre D v) (cols v)) (W : Input n d)
    (closed : ClosedInput w W) : HeapClosed (solutionImage C.scalars W D) := by
  let H : CutHistory ps.get C.widths C.widths := .initial
  let P := L.parameters reg dom chart H
  have sets : solutionImage C.scalars W D = {x | P.Lifts W x} := Set.ext fun x => (L.lifts_iff reg dom chart H W x).symm
  rw [sets]; exact PolyWeakening.lift_heap P (space_idem P reg.scalar) W closed

theorem ChartIndex.scalar_sum [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (L : ChartIndex C cols) {D : State n d} (dom : DomainsClosed (fun _ => w) D)
    (chart : ∀ v, ChartExact w (fibre D v) (cols v)) (i : Fin b) (j : Fin (C.widths.get i)) (xs : Fin (a+2) → Fin d)
    (mem : ∀ t, ((C.scalars i j).variableIndex,xs t) ∈ D) :
    (C.scalars i j).read (w xs) = ∑ t, (C.scalars i j).read (xs t) := by
  let k : ChartPlace C := ⟨i,j⟩
  let l := L.index k
  let op := decode dom l.1 (cols l.1) (chart l.1)
  let z (t : Fin (a+2)) : DomainAt D l.1 := ⟨xs t,(L.variable k) ▸ mem t⟩
  let f := ZMod.ringEquivCongr (L.modulus k)
  have digit (u : Fin d) : f ((C.scalars i j).read u) = ((entry cols l).residues.get u : Nat) := by
    have val := L.values_at (fun _ => u) k
    change (C.scalars i j).read u = ((entry cols l).residues.get u : Nat) at val
    rw [val,map_natCast]
  apply f.injective
  rw [map_sum,digit]
  simp only [digit]
  exact op.law z l.2

theorem ChartIndex.mask_closed [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (L : ChartIndex C cols) (reg : Registered ps d (a+2)) {D : State n d}
    (dom : DomainsClosed (fun _ => w) D) (chart : ∀ v, ChartExact w (fibre D v) (cols v)) (mask : Mask n d)
    (used : UsesMask C.scalars mask) : DomainsClosed (fun _ => w) (pinned D mask) := by
  rcases used with rfl | ⟨i,I,y,rfl⟩
  · simpa [pinned] using dom
  · intro v xs live
    have inD t := (Finset.mem_filter.mp (live t)).1
    refine Finset.mem_filter.mpr ⟨dom v xs inD,decide_eq_true ?_⟩
    intro j hj eqn
    have val t : (C.scalars i j).read (xs t) = y j := of_decide_eq_true (Finset.mem_filter.mp (live t)).2 j hj eqn
    rw [L.scalar_sum dom chart i j xs (fun t => eqn ▸ inD t)]
    exact (Finset.sum_congr rfl (fun t _ => val t)).trans (reg.scalar i (y j))

theorem ChartIndex.component_query [∀ i, _root_.Fact (ps.get i+1).Prime] {w : Op (Fin d) (a+2)}
    (L : ChartIndex C cols) (reg : Registered ps d (a+2)) {D : State n d}
    (dom : DomainsClosed (fun _ => w) D) (chart : ∀ v, ChartExact w (fibre D v) (cols v)) (hw : Idempotent w)
    (qs W : Input n d) (sub : Subsolver n d) (ok : ChildCorrect sub w k lim) (room : recursionRank k qs D ≤ lim)
    (arity : PolyWeakening.ArityBound k W) (closed : ClosedInput w W) (cc : CycleConsistent (listNetwork W) D)
    (big : 1 < largest D) (u : Fin n) (split : PolyNonlinked.canSplit W D u = true)
    (mask : Mask n d) (used : UsesMask C.scalars mask) (a : Fin d) (ha : (u,a) ∈ D) :
    let E := part W D mask (u,a)
    sub W E = true ↔ Sat W E := by
  obtain ⟨_,nf,nl⟩ := PolyNonlinked.split_spec split
  exact ok W _ arity closed (part_closed closed dom hw cc ha mask (L.mask_closed reg dom chart mask used))
    (Or.inr ((rank_drop_domain (qs := qs) arity (by omega) (part_smaller mask ha nf nl cc.1 big (largest_cap D))).trans_le room))

theorem stored_arity (v : Vector (Constraint n d) m) (cap : Bounded v k r) : PolyWeakening.ArityBound k (network v) := by
  intro t h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact (cap i).1

theorem maximumRank_perm (X Y : Input n d) (same : X.Perm Y) (k : Nat) (D : State n d) :
    PolyWeakening.maximumRank k X D ≤ PolyWeakening.maximumRank k Y D := by
  apply Finset.sup_le; intro i _
  obtain ⟨j,eqn⟩ := List.mem_iff_get.mp (same.mem_iff.mp (X.get_mem i))
  change PolyWeakening.rank d k (PolyWeakening.validRows (X.get i) D) ≤ _
  rw [← eqn]
  exact Finset.le_sup (f := fun j : Fin Y.length => PolyWeakening.rank d k (PolyWeakening.validRows (Y.get j) D)) (Finset.mem_univ j)

theorem ranked_checks {w : Op (Fin d) (a+2)} (sub : Subsolver n d) (ok : ChildCorrect sub w k lim)
    (hw : Idempotent w) {qs W : Input n d} {D : State n d} (dom : DomainsClosed (fun _ => w) D)
    (room : recursionRank k qs D ≤ lim) (big : 1 < largest D)
    (arity : PolyWeakening.ArityBound k W) (closed : ClosedInput w W)
    (rank : PolyWeakening.maximumRank k W D ≤ PolyWeakening.maximumRank k qs D) : PolyWeakening.Checks sub w W D := by
  refine ⟨projection_queries sub ok hw W arity closed dom big room,?_⟩
  intro one z hz
  let E := PolyWeakening.pinAt D z
  have inside : E ⊆ D := Finset.filter_subset ..
  have dE : DomainsClosed (fun _ => w) E := by
    intro v x hx
    have mem j := Finset.mem_filter.mp (hx j)
    apply Finset.mem_filter.mpr; refine ⟨dom v _ (fun j => (mem j).1),?_⟩
    by_cases eqn : v = z.1
    · right; exact (congrArg w (funext (fun j => (mem j).2.resolve_left (fun h => h eqn)))).trans (hw _)
    · exact Or.inl eqn
  apply ok _ _ (PolyWeakening.every_arity arity w D) (PolyWeakening.every_closed W w D) dE
  by_cases empty : PolyWeakening.every w D W = []
  · exact Or.inl empty
  · exact Or.inr ((Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.sup_le fun v _ => cap_subset inside (largest_cap D) v))
      ((PolyWeakening.weaker_maximum inside w one arity empty).trans_le rank)).trans_le room)

structure LinearFrame (catalog : Catalog d) (q : Frame n d) (k r : Nat) (child : Frame n d → Prim Bool)
    (sub : Subsolver n d) (lim : Nat) : Prop where
  hw : SpecialWNU catalog.apply
  book : ValidTable catalog.apply (lookup catalog.cuts)
  cap : Bounded q.rows k r
  sufficient : (d+1)^k ≤ r
  dom : DomainsClosed (fun _ => catalog.apply) (domainSet q.dom)
  closed : ClosedInput catalog.apply (network q.rows)
  active : RoundValid catalog (network q.rows) (domainSet q.dom) .linear
  room : recursionRank k (network q.rows) (domainSet q.dom) ≤ lim
  child_agrees : Agrees child sub k r
  child_correct : ChildCorrect sub catalog.apply k lim

theorem LinearFrame.quotient [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (Q : Vector (Constraint n d) m) (cap : Bounded Q k r) (cl : ClosedInput catalog.apply (network Q)) (x) :
    (child ⟨m,Q,(C.pin q.dom x).1⟩).1 = true ↔ Sat (network Q) (domainSet (C.pin q.dom x).1) := by
  rw [f.child_agrees ⟨m,Q,(C.pin q.dom x).1⟩ cap]
  exact L.pin_query reg q.dom f.dom chart f.hw.1.2.1 f.book f.active.2.2.2.2 f.active.2.2.2.1
    _ _ sub f.child_correct f.room (stored_arity Q cap) cl x

structure FrontierFacts (w : Op (Fin d) (a+2)) {D : State n d} (P : Parameters w D) (qs W : Input n d) (k : Nat) : Prop where
  closed : ClosedInput w W
  rank : PolyWeakening.maximumRank k W D ≤ PolyWeakening.maximumRank k qs D
  extendsSolution : ∀ s, NetworkSolution (listNetwork qs) D s → NetworkSolution (listNetwork W) D s
  individual : ∀ r x, P.Lifts (PolyWeakening.single w D W r) x

set_option maxHeartbeats 1200000 in
theorem LinearFrame.critical [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width)
    (absent : ¬ (L.parameters reg f.dom chart H).Lifts (network q.rows) 0) :
    let P := L.parameters reg f.dom chart H
    let W := (Crucial.criticalFrame (prepareWeakening catalog.apply k) C F H child q (fun i => (f.cap i).1)).1
    W.dom = q.dom ∧ Bounded W.rows k r ∧ FrontierFacts catalog.apply P (network q.rows) (network W.rows) k ∧
      (parameterMiss (parameterProbes ps width).1 (C.test F H child W)).1 ≠ none := by
  intro P W
  let V := (Crucial.makePool (prepareWeakening catalog.apply k) q.rows q.dom (fun i => (f.cap i).1)).1
  let order := List.finRange V.count
  let points := (parameterProbes ps width).1
  let cover := Crucial.covers C F H child q V.data order points
  let A := (Crucial.selectCore V.data order cover).1
  let Q (mask : Vector Bool V.count) := (Crucial.frontier V.data order mask).1
  let M (mask : Vector Bool V.count) := Crucial.physicalKeys V.data mask
  have all : M (Crucial.allActive V.count).1 = PolyWeakening.pool catalog.apply (domainSet q.dom) (network q.rows) :=
    Crucial.keys_complete _ _ _ _
  have inj : Function.Injective (Crucial.keyAt V.data) := Crucial.pool_keys_injective _ _ _ _
  have perm mask : (network (Q mask).data).Perm (PolyWeakening.network (M mask)) := Crucial.frontier_perm V.data inj mask
  have le mask : M mask ⊆ PolyWeakening.pool catalog.apply (domainSet q.dom) (network q.rows) := all ▸ Crucial.keys_subset V.data mask
  have cap mask : Bounded (Q mask).data k r := Crucial.frontier_bounded V.data order mask (fun i => (f.cap i).1)
    (fun i => (Crucial.pool_tuples _ _ _ f.cap i).trans (max_le (Nat.le_refl r) f.sufficient))
  have cl mask : ClosedInput catalog.apply (network (Q mask).data) := fun t h =>
    PolyWeakening.frontier_closed f.closed f.dom (le mask) t ((perm mask).mem_iff.mp h)
  have full mask : (cover mask).1 = true ↔ ∀ x, P.Lifts (network (Q mask).data) x :=
    Crucial.covers_parameters C F ef L reg q f.dom chart H child _ mask (cl mask) (f.quotient L reg chart _ (cap mask) (cl mask))
  have miss : (cover (Crucial.allActive V.count).1).1 = false := by
    apply Bool.eq_false_iff.mpr; intro yes
    have h := (Crucial.lifts_perm P (perm _) 0).mp ((full _).mp yes 0)
    rw [all] at h
    exact absent ((PolyWeakening.initial_lifts P _ 0).mp h)
  obtain ⟨notAll,singles⟩ := Crucial.single_coverage _ P V.data inj all cover full miss
  have actual : W = ⟨(Q A).count,(Q A).data,q.dom⟩ := by
    let result ord := (Crucial.frontier V.data ord (Crucial.selectCore V.data ord (Crucial.covers C F H child q V.data ord points)).1).1
    let frame ord : Frame n d := ⟨(result ord).count,(result ord).data,q.dom⟩
    exact congrArg frame (indices_value _)
  rw [actual]
  refine ⟨rfl,cap A,⟨cl A,(maximumRank_perm _ _ (perm A) k _).trans (PolyWeakening.frontier_rank f.active.1.1 (stored_arity _ f.cap) (le A)),?_,singles⟩,?_⟩
  · intro s h
    exact ⟨h.1,(Crucial.rows_perm (perm A) s).mpr ((PolyWeakening.network_spec _ s).mpr
      (fun c hc => (PolyWeakening.pool_spec h.1).mpr h c (le A hc)))⟩
  · intro hit
    change (parameterMiss points (C.test F H child ⟨(Q A).count,(Q A).data,q.dom⟩)).1.isNone = false at notAll
    rw [hit] at notAll; exact Bool.noConfusion notAll

def AnswerValid (w : Op (Fin d) a) (q : Frame n d) (possible : Prop) : Bool ⊕ Board n d Bool → Prop
  | .inl answer => answer = true ↔ possible
  | .inr E => domainSet E ⊂ domainSet q.dom ∧ DomainsClosed (fun _ => w) (domainSet E) ∧
      ∀ s, NetworkSolution (listNetwork (network q.rows)) (domainSet q.dom) s → InDomain s (domainSet E)

def SliceValid [∀ i, _root_.Fact (ps.get i+1).Prime] (w : Op (Fin d) a) (q : Frame n d)
    (feasible : PolyMixed.Space (fun i => ps.get i+1) width.get → Prop) : SliceStep n d ps width → Prop
  | .finish ans => AnswerValid w q (∃ x, feasible x) ans
  | .next cut => (∀ y, feasible y → ∃ x, cut.map x = y) ∧ (∑ i, cut.widths.get i) < ∑ i, width.get i

theorem SliceStep.fromComponent_valid [∀ i, _root_.Fact (ps.get i+1).Prime] (w : Op (Fin d) a) (q : Frame n d)
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact)
    {feasible good : PolyMixed.Space (fun i => ps.get i+1) width.get → Prop} {t : PolyMixed.Space (fun i => ps.get i+1) width.get}
    (implies : ∀ x, feasible x → good x) (bad : ¬ good t) (result : ComponentResult (ProductRow ps.get width.get))
    (valid : result.Valid good PolyMixed.Accepts t) : SliceValid w q feasible (fromComponent F width result).1 := by
  cases result with
  | clear => exact (bad valid).elim
  | empty => exact ⟨Bool.noConfusion,fun ⟨x,h⟩ => (valid x (implies x h)).elim⟩
  | row row =>
    obtain ⟨miss,contains⟩ := valid
    change SliceValid w q feasible (fromCut (cutFamily F width row).1).1
    cases pick : (cutFamily F width row).1 with
    | none =>
      refine ⟨Bool.noConfusion,?_⟩
      rintro ⟨x,h⟩
      obtain ⟨cut,mem,_⟩ := (cutFamily_range F ef width row x).mpr (contains x (implies x h))
      rw [pick] at mem; contradiction
    | some cut =>
      refine ⟨fun y h => ?_,cutFamily_decreases F ef width row pick ⟨t,miss⟩⟩
      obtain ⟨s,mem,rep⟩ := (cutFamily_range F ef width row y).mpr (contains y (implies y h))
      rw [pick] at mem; obtain rfl := Option.mem_some_iff.mp mem
      exact rep

theorem guarded_value (rows : Vector (Constraint n d) m) (cap : Bounded rows k r) (failed : α)
    (f : Bounded rows k r → Prim α) : (guarded rows k r failed f).1 = (f cap).1 := by
  change (if h : (shapeCheck k r rows).1 = true then f _ else Prim.ret failed).1 = _
  rw [dite_eq_left ((shapeCheck_spec rows).mpr cap)]

theorem branchOn_value (test : Prim Bool) (yes no : Unit → Prim α) :
    (branchOn test yes no).1 = (if test.1 then (yes ()).1 else (no ()).1) := by
  change (Prim.branch test.1 yes no).1 = _; cases test.1 <;> rfl

theorem onOption_value (opt : Prim (Option α)) (none : Unit → Prim β) (some : α → Prim β) :
    (onOption opt none some).1 = (match opt.1 with | .none => (none ()).1 | .some x => (some x).1) := by
  change (match opt.1 with | .none => none () | .some x => some x).1 = _
  cases opt.1 <;> rfl

theorem LinearFrame.refine_valid [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width)
    (W : Frame n d) (eqD : W.dom = q.dom) (cap : Bounded W.rows k r)
    (facts : FrontierFacts catalog.apply (L.parameters reg f.dom chart H) (network q.rows) (network W.rows) k)
    (cc : CycleConsistent (listNetwork (network W.rows)) (domainSet q.dom))
    (irr : Irreducible (listNetwork (network W.rows)) (domainSet q.dom))
    (weak : SolutionsSubdirect (listNetwork (PolyWeakening.every catalog.apply (domainSet q.dom) (network W.rows))) (domainSet q.dom))
    (t : ProductPoint ps.get width.get) (bad : H.map t.value ∉ solutionImage C.scalars (network W.rows) (domainSet q.dom)) :
    SliceValid catalog.apply q (fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom))
      (C.refineMiss F H (List.finRange d) W child t).1 := by
  obtain ⟨m,R,E⟩ := W; dsimp only at eqD; subst E
  let W : Frame n d := ⟨m,R,q.dom⟩
  let P := L.parameters reg f.dom chart H
  let good x := H.map x ∈ solutionImage C.scalars (network R) (domainSet q.dom)
  let feasible x := H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  have relax x : feasible x → good x := fun ⟨s,sol,point⟩ => ⟨s,facts.extendsSolution s sol,point⟩
  have absent : ¬ P.Lifts (network R) t.value := fun h => bad ((L.lifts_iff reg f.dom chart H _ _).mp h)
  rw [MixedChart.refineMiss,onOption_value]
  cases root : (findRoot R q.dom).1 with
  | none =>
    have nf := PolyWeakening.crucial_not_fragmented P (network R) t.value absent (fun i => facts.individual i t.value)
    have linked := PolyWeakening.split_or_linked _ _ nf cc.1 ((findRoot_spec R q.dom).symm.trans root)
    have pre : Premises P (network R) := ⟨⟨f.hw,f.active.2.2.1,facts.closed,cc,irr,linked,
      linear_free f.book f.hw f.active.2.2.2.2 f.dom,weak⟩,facts.individual⟩
    have law := L.linked_law C W reg f.dom chart F ef H pre child (f.quotient L reg chart R cap facts.closed) t bad
    change SliceValid catalog.apply q feasible (SliceStep.fromCut (C.linkedCut F H child W t).1).1
    cases cut : (C.linkedCut F H child W t).1 with
    | none =>
      rw [cut] at law
      exact ⟨Bool.noConfusion,fun ⟨x,h⟩ => (law x (relax x h)).elim⟩
    | some cut =>
      rw [cut] at law
      exact ⟨fun y h => (law.1 y).mpr (relax y h),law.2⟩
  | some u =>
    have split := List.find?_some ((findRoot_spec R q.dom).symm.trans root)
    have each := C.nonlinked_spec F ef H W u child sub (fun E => f.child_agrees {W with dom := E} cap)
      reg.distinct split (L.image_heap reg f.dom chart _ facts.closed)
      (L.component_query reg f.dom chart f.hw.1.2.1 _ _ sub f.child_correct f.room (stored_arity R cap) facts.closed cc f.active.2.2.2.1 u split) t
    exact SliceStep.fromComponent_valid catalog.apply q F ef relax bad _ each

theorem LinearFrame.check_valid [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width)
    (W : Frame n d) (eqD : W.dom = q.dom) (cap : Bounded W.rows k r)
    (facts : FrontierFacts catalog.apply (L.parameters reg f.dom chart H) (network q.rows) (network W.rows) k)
    (t : ProductPoint ps.get width.get) (bad : H.map t.value ∉ solutionImage C.scalars (network W.rows) (domainSet q.dom)) :
    SliceValid catalog.apply q (fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom))
      (C.checkFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) W child t).1 := by
  obtain ⟨m,R,X⟩ := W; dsimp only at eqD; subst X
  let W : Frame n d := ⟨m,R,q.dom⟩
  let E := (regularFrontier (projectionBook k) (prepareWeakening catalog.apply k) child W (fun i => (cap i).1)).1
  let possible := fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  have checks := ranked_checks sub f.child_correct f.hw.1.2.1 f.dom f.room f.active.2.2.2.1 (stored_arity R cap) facts.closed facts.rank
  have regular := PolyWeakening.regularDomains_spec sub (network R) facts.closed f.dom f.active.2.2.1 checks
  have agrees := regularFrontier_value catalog.apply child W cap f.sufficient f.child_agrees
  change domainSet E = _ at agrees
  rw [← agrees] at regular
  unfold MixedChart.checkFrontier
  erw [guarded_value R cap]
  change SliceValid catalog.apply q possible (branchOn (domainEq E q.dom) (fun _ => C.refineMiss F H (List.finRange d) W child t) (fun _ => Prim.ret (.finish (.inr E)))).1
  rw [branchOn_value]
  by_cases same : domainSet E = domainSet q.dom
  · rw [(domainEq_spec ..).mpr same,ite_eq_left rfl]
    obtain ⟨cc,irr,weak⟩ := regular.2.2.2 same
    exact f.refine_valid L reg chart F ef H W rfl cap facts cc irr weak t bad
  · rw [Bool.eq_false_iff.mpr (fun y => same ((domainEq_spec ..).mp y)),ite_eq_right Bool.noConfusion]
    exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨regular.1,same⟩,regular.2.1,fun s h => regular.2.2.1 s (facts.extendsSolution s h)⟩

theorem LinearFrame.search_valid [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width)
    (missing : H.map 0 ∉ solutionImage C.scalars (network q.rows) (domainSet q.dom)) :
    SliceValid catalog.apply q (fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom))
      (C.searchFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q (fun i => (f.cap i).1) child).1 := by
  let W := (Crucial.criticalFrame (prepareWeakening catalog.apply k) C F H child q (fun i => (f.cap i).1)).1
  let points := (parameterProbes ps width).1
  let test := C.test F H child W
  let possible := fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  obtain ⟨same,cap,facts,existsMiss⟩ := f.critical L reg chart F ef H (fun h => missing ((L.lifts_iff reg f.dom chart H _ 0).mp h))
  change SliceValid catalog.apply q possible (onOption (parameterMiss points test) (fun _ => Prim.ret (.finish (.inl true))) (C.checkFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) W child)).1
  rw [onOption_value]
  cases hit : (parameterMiss points test).1 with
  | none => exact (existsMiss hit).elim
  | some t =>
    have found : ((! (test t).1) = true) := by
      have eqn : points.find? (fun x => ! (test x).1) = some t := (findStored_result ..).symm.trans hit
      exact List.find?_some (p := fun x => !(test x).1) eqn
    have bad : H.map t.value ∉ solutionImage C.scalars (network W.rows) (domainSet q.dom) := by
      intro h
      have pin : ∀ u, (child {W with dom := (C.pin W.dom u).1}).1 = true ↔ Sat (network W.rows) (domainSet (C.pin W.dom u).1) := by
        intro u
        rw [same]; exact f.quotient L reg chart _ cap facts.closed u
      have yes := (C.test_spec F ef H child W pin t).mpr (same ▸ h)
      change (! (test t).1) = true at found
      exact Bool.noConfusion ((congrArg Bool.not yes).symm.trans found)
    exact f.check_valid L reg chart F ef H W same cap facts t bad


theorem LinearFrame.round_valid [∀ i, _root_.Fact (ps.get i+1).Prime] (f : LinearFrame catalog q k r child sub lim)
    (L : ChartIndex C cols) (reg : Registered ps d (catalog.excessArity+2))
    (chart : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v))
    (F : ProductFields ps.get) (ef : ∀ i, (F.field i).1.Exact) (H : CutHistory ps.get C.widths width) :
    SliceValid catalog.apply q (fun x => H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom))
      (C.linearRound F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q (fun i => (f.cap i).1) child).1 := by
  let z := (zeroProduct ps width).1
  let viable x := H.map x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  let test := C.test F H child q z
  let search := C.searchFrontier F H (DomainTables.prepare catalog k r) (prepareWeakening catalog.apply k) q (fun i => (f.cap i).1) child
  have zero : test.1 = true ↔ viable 0 := (C.test_spec F ef H child q (f.quotient L reg chart q.rows f.cap f.closed) z).trans
    (by rw [show z.value = _ from zeroProduct_value ps width])
  change SliceValid catalog.apply q viable (branchOn test (fun _ => Prim.ret (.finish (.inl true)))
    (fun _ => branchOn (noParameters width) (fun _ => Prim.ret (.finish (.inl false))) (fun _ => search))).1
  rw [branchOn_value]
  cases h : test.1 with
  | true => exact ⟨fun _ => ⟨0,zero.mp h⟩,fun _ => rfl⟩
  | false =>
    have miss : ¬ viable 0 := fun hit => Bool.noConfusion (h.symm.trans (zero.mpr hit))
    simp only [Bool.false_eq_true,ite_false,branchOn_value]
    cases empty : (noParameters width).1 with
    | false => exact f.search_valid L reg chart F ef H miss
    | true =>
      have widths := (Prim.allVec_spec width zeroWord).mp empty
      refine ⟨Bool.noConfusion,?_⟩
      rintro ⟨x,hx⟩
      have ex : x = 0 := by
        funext i j
        have small := (zeroWord_spec _).mp (widths i)
        have := j.isLt
        omega
      exact (miss (ex ▸ hx)).elim

theorem iterateSlices_valid [∀ i, _root_.Fact (ps.get i+1).Prime] {start : Vector Nat b}
    (w : Op (Fin d) a) (q : Frame n d) (possible : PolyMixed.Space (fun i => ps.get i+1) start.get → Prop)
    (step : (s : ChartState ps start) → Prim (SliceStep n d ps s.width))
    (good : ∀ s, SliceValid w q (fun x => possible (s.history.map x)) (step s).1)
    (fuel : Nat) (s : ChartState ps start) (room : (∑ i, s.width.get i) < fuel) :
    AnswerValid w q (∃ x, possible (s.history.map x)) (iterateSlices step fuel s).1 := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have valid := good s
    rw [iterateSlices,Prim.down]
    dsimp only [Bind.bind,Prim.seq,Prim.tag,Prim.ret]
    cases h : (step s).1 with
    | finish out => exact (h ▸ valid : SliceValid w q _ (.finish out))
    | next cut =>
      obtain ⟨contains,drop⟩ := (h ▸ valid : SliceValid w q _ (.next cut))
      let next : ChartState ps start := ⟨cut.widths,s.history.extend cut⟩
      have smaller : (∑ i, next.width.get i) < fuel := by change (∑ i, cut.widths.get i) < fuel; omega
      have ihere := ih next smaller
      have eqv : (∃ x, possible (next.history.map x)) ↔ ∃ x, possible (s.history.map x) :=
        ⟨fun ⟨x,hx⟩ => ⟨cut.map x,hx⟩,fun ⟨x,hx⟩ => by obtain ⟨y,eqn⟩ := contains x hx; exact ⟨y,(congrArg (fun u => possible (s.history.map u)) eqn).mpr hx⟩⟩
      exact (congrArg (fun p => AnswerValid w q p (iterateSlices step fuel next).1) (propext eqv)).mp ihere

/-- Exact residual decisions and safe strict domain restrictions for every
reachable linear frame with its lower-rank child interpreter. -/
theorem linearResidual_valid {T : Template S (Fin d)} (catalog : Catalog d) (cert : catalog.Valid T)
    (ps : Vector Nat b) (reg : Registered ps d (catalog.excessArity+2)) (F : ProductFields ps.get)
    (ef : ∀ i, let _ : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩; (F.field i).1.Exact)
    (q : Frame n d) (f : LinearFrame catalog q k r child sub lim) :
    AnswerValid catalog.apply q (Sat (network q.rows) (domainSet q.dom))
      (linearResidual (DomainTables.prepare catalog k r) ⟨prepareWeakening catalog.apply k,b,ps,F,d.log2⟩ child q).1 := by
  let _ (i : Fin b) : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩
  let C := (mixedChart ps (prepareFibre catalog) q.dom).1
  let cols := columnsAt catalog.charts (domainSet q.dom)
  have model : ∀ v, ChartExact catalog.apply (fibre (domainSet q.dom) v) (cols v) :=
    lookup_exact catalog.charts cert.coordinates f.dom f.active.2.2.1
  let L := chartIndex C cols (mixedChart_labels ps catalog q.dom) reg (column_registered f.dom cols model f.hw.1.2.1 reg)
  let possible := fun x => x ∈ solutionImage C.scalars (network q.rows) (domainSet q.dom)
  let step (s : ChartState ps C.widths) := C.linearRound F s.history (DomainTables.prepare catalog k r)
    (prepareWeakening catalog.apply k) q (fun i => (f.cap i).1) child
  have result := iterateSlices_valid catalog.apply q possible step (fun s => f.round_valid L reg model F ef s.history)
    (n*d.log2+1) ⟨C.widths,.initial⟩ (Nat.lt_succ_of_le (L.initial_dimension f.dom model))
  have eqn : (∃ x, possible x) ↔ Sat (network q.rows) (domainSet q.dom) :=
    ⟨fun ⟨_,s,h,_⟩ => ⟨s,h⟩,fun ⟨s,h⟩ => ⟨_,s,h,rfl⟩⟩
  unfold linearResidual
  erw [guarded_value q.rows f.cap]
  change AnswerValid _ q _ (iterateSlices step (q.dom.toArray.size * d.log2 + 1) ⟨C.widths,.initial⟩).1
  rw [Vector.size_toArray,← eqn]
  exact result

/-- A Boolean result decides the input. A domain retry has exactly the same solvability. -/
theorem linearResidual_agrees {T : Template S (Fin d)} (catalog : Catalog d) (cert : catalog.Valid T)
    (ps : Vector Nat b) (reg : Registered ps d (catalog.excessArity+2)) (F : ProductFields ps.get)
    (ef : ∀ i, let _ : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩; (F.field i).1.Exact)
    (q : Frame n d) (f : LinearFrame catalog q k r child sub lim) :
    match (linearResidual (DomainTables.prepare catalog k r)
        ⟨prepareWeakening catalog.apply k,b,ps,F,d.log2⟩ child q).1 with
    | .inl answer => answer = true ↔ Sat (network q.rows) (domainSet q.dom)
    | .inr E => Sat (network q.rows) (domainSet E) ↔ Sat (network q.rows) (domainSet q.dom) := by
  have valid := linearResidual_valid catalog cert ps reg F ef q f
  cases h : (linearResidual (DomainTables.prepare catalog k r)
      ⟨prepareWeakening catalog.apply k,b,ps,F,d.log2⟩ child q).1 with
  | inl answer =>
    rw [h] at valid
    exact valid
  | inr E =>
    rw [h] at valid
    obtain ⟨smaller,_,keep⟩ := valid
    exact ⟨fun ⟨s,hs⟩ => ⟨s,fun i => smaller.subset (hs.1 i),hs.2⟩,
      fun ⟨s,hs⟩ => ⟨s,keep s hs,hs.2⟩⟩

end ZhukCSP.Stored

