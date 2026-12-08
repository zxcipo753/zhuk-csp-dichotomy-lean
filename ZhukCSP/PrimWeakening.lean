import ZhukCSP.PrimCycleInput
import ZhukCSP.PrimLookupTree
import ZhukCSP.PolyWeakening

namespace ZhukCSP.Stored
open PolyWeakening

/-- The old table and the coherent tuples determine all strict weakenings on
this scope. Each probe carries a stored tuple of template-bounded length. -/
inductive LocalProbe (d h : Nat) where
  | old (t : Vector (Fin d) h)
  | coherent (t : Vector (Fin d) h)
  deriving DecidableEq

def tupleEq (x y : Vector (Fin d) h) : Prim Bool :=
  Prim.seq (Prim.length x) fun len =>
    Prim.allBelow (fun i => do
      let a ← Prim.read x i
      let b ← Prim.read y i
      Prim.equal a b) len.val (Nat.le_of_eq len.property)

theorem tupleEq_spec (x y : Vector (Fin d) h) : (tupleEq x y).1 = true ↔ x = y := by
  change (Prim.allBelow _ x.toArray.size (Nat.le_of_eq x.size_toArray)).1 = true ↔ _
  rw [Prim.allBelow_spec]
  simp only [x.size_toArray, Fin.is_lt, forall_const]
  change (∀ i, (Prim.equal (x.get i) (y.get i)).1 = true) ↔ _
  simp only [Prim.equal_spec]
  exact ⟨fun he => Vector.ext (fun i hi => he ⟨i,hi⟩),fun e i => congrArg (fun v : Vector _ h => v.get i) e⟩

theorem tupleEq_cost (x y : Vector (Fin d) h) : (tupleEq x y).2 ≤ 2+h*8 := by
  let f (i : Fin h) := Prim.seq (Prim.read x i) fun a => Prim.seq (Prim.read y i) (Prim.equal a)
  have b := Prim.allBelow_cost f h (Nat.le_refl _) 3 (fun _ => Nat.le_refl 3)
  change 1+(Prim.allBelow f x.toArray.size _).steps ≤ _
  simp only [x.size_toArray]
  omega

def localTest (q : Constraint n d) (D : Board n d Bool) (t : LocalProbe d q.arity) : Prim Bool := do
  let _ ← Prim.tag
  match t with
  | .old row => Prim.anyList (tupleEq row) q.tuples
  | .coherent row => q.valid D row

private theorem coherent_spec (q : Constraint n d) (D : Board n d Bool) (v : Vector (Fin d) q.arity) :
    (q.valid D v).1 = true ↔ Coherent q.table (domainSet D) v.get := by
  let all := {q with tuples := [v]}
  have h := all.valid_spec D v (by simp [all])
  have mem : v.get ∈ all.table.rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,by simp [all],rfl⟩)
  exact h.trans ⟨And.right, fun live => ⟨mem,live⟩⟩

private theorem test_old (q : Constraint n d) (D : Board n d Bool) (v : Tuple (Fin d) q.arity) :
    (localTest q D (.old (Vector.ofFn v))).1 = true ↔ v ∈ q.table.rows := by
  change (Prim.anyList _ q.tuples).1 = true ↔ v ∈ (q.tuples.map Vector.get).toFinset
  rw [Prim.anyList_spec, List.mem_toFinset, List.mem_map]
  simp only [tupleEq_spec]
  constructor
  · rintro ⟨_,hw,rfl⟩
    exact ⟨_,hw,funext (get_ofFn v)⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,Vector.ext (fun i hi => get_ofFn w.get ⟨i,hi⟩)⟩

private theorem test_coherent (q : Constraint n d) (D : Board n d Bool) (v : Tuple (Fin d) q.arity) :
    (localTest q D (.coherent (Vector.ofFn v))).1 = true ↔ Coherent q.table (domainSet D) v := by
  exact (coherent_spec q D (Vector.ofFn v)).trans (by rw [show (Vector.ofFn v).get = v from funext (get_ofFn v)])

def localBound (k r : Nat) := 2+r*(2+k*8+4)+validBound k

theorem localTest_cost (q : Constraint n d) (D : Board n d Bool) (t : LocalProbe d q.arity) :
    (localTest q D t).2 ≤ localBound q.arity q.tuples.length := by
  cases t with
  | old v =>
    have h := Prim.anyList_cost (tupleEq v) q.tuples _ (tupleEq_cost v)
    change 1+(Prim.anyList (tupleEq v) q.tuples).steps ≤ _
    unfold localBound; omega
  | coherent v =>
    have h := q.valid_cost D v
    change 1+(q.valid D v).steps ≤ _
    unfold localBound; omega

private def enumerateTuples (U : Finset (Tuple (Fin d) h)) := (ordered U).map Vector.ofFn

private theorem enumerate_mem (v : Vector (Fin d) h) (U : Finset (Tuple (Fin d) h)) :
    v ∈ enumerateTuples U ↔ v.get ∈ U := by
  simp only [enumerateTuples, ordered, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨t,ht,rfl⟩
    simpa only [show (Vector.ofFn t).get = t from funext (get_ofFn t)] using ht
  · intro hv
    exact ⟨_,hv,Vector.ext (fun i hi => get_ofFn v.get ⟨i,hi⟩)⟩

private def probes (d h : Nat) : List (LocalProbe d h) :=
  let ts := enumerateTuples (Finset.univ : Finset (Tuple (Fin d) h))
  ts.map LocalProbe.old ++ ts.map LocalProbe.coherent

private theorem probes_total (t : LocalProbe d h) : t ∈ probes d h := by
  have all (v : Vector (Fin d) h) := (enumerate_mem v Finset.univ).mpr (Finset.mem_univ _)
  cases t with
  | old v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,all v,rfl⟩)
  | coherent v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v,all v,rfl⟩)

private def choices (w : Op (Fin d) a) (h : Nat) (bits : LocalProbe d h → Bool) :
    List (List (Vector (Fin d) h)) := by
  let strict (U : Finset (Tuple (Fin d) h)) :=
    (∀ t ∈ U, bits (.coherent (Vector.ofFn t)) = true) ∧
    (∀ t, bits (.old (Vector.ofFn t)) = true ∧ bits (.coherent (Vector.ofFn t)) = true → t ∈ U) ∧
    (∃ t ∈ U, ¬ bits (.old (Vector.ofFn t)) = true) ∧
    Preserves w (fun t => t ∈ U)
  letI (U : Finset (Tuple (Fin d) h)) : Decidable (strict U) := by
    unfold strict Preserves
    infer_instance
  exact (ordered (Finset.univ.powerset.filter strict)).map enumerateTuples

abbrev WeakTree (d h : Nat) := LookupTree (LocalProbe d h) (List (List (Vector (Fin d) h)))

/-- For a fixed template and arity, only the precomputed finite tree is
supplied to a weakening call. Its leaves contain full tuple arrays. -/
def weakTree (w : Op (Fin d) a) (h : Nat) : WeakTree d h :=
  LookupTree.prepare (probes d h) (choices w h)

def weaken (q : Constraint n d) (D : Board n d Bool) (tree : WeakTree d q.arity) : Prim (List (Constraint n d)) := do
  let leaves ← tree.run (localTest q D)
  Prim.mapList (fun ts => Prim.ret {q with tuples := ts}) leaves

private theorem leaf_table (q : Constraint n d) (U : Finset (Tuple (Fin d) q.arity)) :
    ({q with tuples := enumerateTuples U}).table = withRows q.table U := by
  have rows : ((enumerateTuples U).map Vector.get).toFinset = U := by
    ext f
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨v,hv,rfl⟩; exact (enumerate_mem v U).mp hv
    · intro h
      have same : (Vector.ofFn f).get = f := funext (get_ofFn f)
      exact ⟨_,(enumerate_mem _ U).mpr (same.symm ▸ h),same⟩
  exact congrArg (fun r => (⟨q.arity,q.scope.get,r⟩ : Table _ _)) rows

private theorem choices_agree (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a) :
    choices w q.arity (fun p => (localTest q D p).1) =
      (ordered (supersets w (domainSet D) q.table)).map enumerateTuples := by
  classical
  unfold choices supersets
  apply congrArg (fun V => (ordered V).map enumerateTuples)
  ext U
  simp only [Finset.mem_filter, test_coherent, test_old]
  have all := Finset.mem_powerset.mpr (Finset.subset_univ U)
  exact (and_iff_right all).trans (all_supersets w (domainSet D) q.table U).symm

theorem weaken_agrees (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a) :
    (weaken q D (weakTree w q.arity)).1.map Constraint.table =
      alternatives w (domainSet D) q.table := by
  change (Prim.mapList (fun ts => Prim.ret {q with tuples := ts}) _).1.map Constraint.table = _
  rw [Prim.mapList_result, weakTree, LookupTree.run_prepare_full _ probes_total, choices_agree]
  have collect (us : List (Finset (Tuple (Fin d) q.arity))) :
      ((us.map enumerateTuples).map (fun ts => {q with tuples := ts})).map Constraint.table =
        us.map (withRows q.table) := by
    induction us with
    | nil => rfl
    | cons u us ih => exact congrArg₂ List.cons (leaf_table q u) ih
  exact collect (ordered (supersets w (domainSet D) q.table))

theorem weaken_cost (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a) :
    (weaken q D (weakTree w q.arity)).2 ≤
      2 + (probes d q.arity).length*(localBound q.arity q.tuples.length+4) + 4*(2^(d^q.arity)) := by
  let lookup := (weakTree w q.arity).run (localTest q D)
  have probed := LookupTree.run_prepare_cost (probes d q.arity) (choices w _) _ _ (localTest_cost q D)
  change lookup.steps ≤ _ at probed
  have mapped := Prim.mapList_cost (fun ts => Prim.ret {q with tuples := ts}) lookup.1 0 (fun _ => Nat.le_refl 0)
  have length : lookup.1.length ≤ 2^(d^q.arity) := by
    change List.length (((LookupTree.prepare (probes d q.arity) (choices w q.arity)).run (localTest q D)).result) ≤ _
    rw [LookupTree.run_prepare_full _ probes_total, choices_agree]
    have count (us : List (Finset (Tuple (Fin d) q.arity))) :
        (us.map enumerateTuples).length = us.length := List.length_map _
    exact (count (ordered (supersets w (domainSet D) q.table))).le.trans
      ((Finset.length_sort _).le.trans (alternatives_bound w (domainSet D) q.table))
  change lookup.steps+(Prim.mapList (fun ts => Prim.ret {q with tuples := ts}) lookup.1).steps ≤ _
  rw [Nat.mul_comm 4]
  omega

def weakeningWidth (d k : Nat) := 2^((d+1)^k)

def weakeningBound (d k r : Nat) :=
  2+((d+1)^k+(d+1)^k)*(localBound k r+4)+4*weakeningWidth d k

private theorem tuple_bound (d : Nat) (hk : h ≤ k) : d^h ≤ (d+1)^k :=
  (Nat.pow_le_pow_left (Nat.le_succ d) h).trans (Nat.pow_le_pow_right (Nat.zero_lt_succ d) hk)

theorem weaken_length (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a) (hk : q.arity ≤ k) :
    (weaken q D (weakTree w q.arity)).1.length ≤ weakeningWidth d k := by
  have e := congrArg List.length (weaken_agrees q D w)
  simp only [List.length_map, alternatives, ordered,Finset.length_sort] at e
  exact e.le.trans ((alternatives_bound w (domainSet D) q.table).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (tuple_bound d hk)))

theorem weaken_output_bound (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a)
    (hk : q.arity ≤ k) {v} (mem : v ∈ (weaken q D (weakTree w q.arity)).1) :
    v.arity ≤ k ∧ v.tuples.length ≤ (d+1)^k := by
  change v ∈ (Prim.mapList _ ((weakTree w q.arity).run (localTest q D)).1).1 at mem
  rw [Prim.mapList_result,weakTree,LookupTree.run_prepare_full _ probes_total,choices_agree] at mem
  obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp mem
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp ht
  refine ⟨hk,?_⟩
  change (enumerateTuples U).length ≤ _
  rw [enumerateTuples,List.length_map,ordered,Finset.length_sort]
  exact PolyWeakening.row_bound U hk

theorem weaken_bounded (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a)
    (hk : q.arity ≤ k) (hr : q.tuples.length ≤ r) :
    (weaken q D (weakTree w q.arity)).2 ≤ weakeningBound d k r := by
  apply (weaken_cost q D w).trans
  have count : (probes d q.arity).length = d^q.arity + d^q.arity := by simp [probes,enumerateTuples,ordered]
  rw [count]
  have shape := tuple_bound d hk
  have width := Nat.pow_le_pow_right (by decide : 0 < 2) shape
  unfold weakeningBound weakeningWidth localBound validBound
  gcongr

private theorem enumerate_relation (U : Finset (Tuple (Fin d) h)) :
    ((enumerateTuples U).map Vector.get).toFinset = U := by
  ext t
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩; exact (enumerate_mem v U).mp hv
  · intro h
    have eqn : (Vector.ofFn t).get = t := funext (get_ofFn t)
    exact ⟨Vector.ofFn t,(enumerate_mem _ _).mpr (eqn.symm ▸ h),eqn⟩

/-- The leaves retain the exact relation of each alternative, independently
of the scope vector to which the caller attaches them. -/
theorem weakTree_relations (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a) :
    ((weakTree w q.arity).run (localTest q D)).1.map (fun ts => (ts.map Vector.get).toFinset) =
      ordered (supersets w (domainSet D) q.table) := by
  rw [weakTree,LookupTree.run_prepare_full _ probes_total,choices_agree]
  erw [List.map_map]
  conv_rhs => rw [← List.map_id (ordered (supersets w (domainSet D) q.table))]
  exact List.map_congr_left fun U _ => enumerate_relation U

theorem weakTree_run_cost (q : Constraint n d) (D : Board n d Bool) (w : Op (Fin d) a)
    (hk : q.arity ≤ k) (hr : q.tuples.length ≤ r) :
    ((weakTree w q.arity).run (localTest q D)).2 ≤ weakeningBound d k r := by
  let leaves := (weakTree w q.arity).run (localTest q D)
  let emit (ts : List (Vector (Fin d) q.arity)) := Prim.ret {q with tuples := ts}
  have h : leaves.steps + (Prim.mapList emit leaves.1).steps ≤ weakeningBound d k r := weaken_bounded q D w hk hr
  exact (Nat.le_add_right leaves.steps _).trans h

end ZhukCSP.Stored
