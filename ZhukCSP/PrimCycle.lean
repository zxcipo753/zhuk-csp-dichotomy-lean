import ZhukCSP.PrimPairs
import ZhukCSP.PrimVerifier
import ZhukCSP.CycleClosure

namespace ZhukCSP.Stored
open Prim

/-- A constraint after decoding or weakening. Both its scope and each allowed
tuple occupy actual storage. -/
structure Constraint (n d : Nat) where
  arity : Nat
  scope : Vector (Fin n) arity
  tuples : List (Vector (Fin d) arity)

def Constraint.table (q : Constraint n d) : Table (Fin n) (Fin d) :=
  ⟨q.arity, q.scope.get, (q.tuples.map Vector.get).toFinset⟩

def domainSet (D : Board n d Bool) : Domains (Fin n) (Fin d) :=
  Finset.univ.filter (fun z => (atCell D z).1 = true)

@[simp] theorem domain_mem (D : Board n d Bool) (z) : z ∈ domainSet D ↔ (atCell D z).1 = true := by
  simp [domainSet]

def Constraint.valid (q : Constraint n d) (D : Board n d Bool) (t : Vector (Fin d) q.arity) : Prim Bool :=
  Prim.every q.arity fun i => do
    let v ← Prim.read q.scope i
    let a ← Prim.read t i
    Prim.both (atCell D (v,a)) fun _ =>
      Prim.every q.arity fun j => do
        let u ← Prim.read q.scope j
        Prim.whenTrue (Prim.equal v u) fun _ => do
          let b ← Prim.read t j
          Prim.equal a b

theorem Constraint.valid_spec (q : Constraint n d) (D : Board n d Bool) (t : Vector (Fin d) q.arity)
    (ht : t ∈ q.tuples) : (q.valid D t).1 = true ↔ q.table.Valid (domainSet D) t.get := by
  have mem : t.get ∈ q.table.rows := List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  change (Prim.every _ _).1 = true ↔ _ ∧ _
  simp only [Prim.every_spec]
  change (∀ i, (Prim.both (atCell D _) _).1 = true) ↔ _
  simp only [Prim.both_spec, Prim.every_spec]
  change (∀ i, (atCell D (q.scope.get i,t.get i)).1 = true ∧
    ∀ j, (Prim.whenTrue (Prim.equal _ _) _).1 = true) ↔ _
  simp only [Prim.whenTrue_spec, Prim.equal_spec]
  change (∀ i, (atCell D (q.scope.get i,t.get i)).1 = true ∧
    ∀ j, q.scope.get i = q.scope.get j → (Prim.equal (t.get i) (t.get j)).1 = true) ↔ _
  simp only [Prim.equal_spec, domain_mem]
  exact ⟨fun h => ⟨mem, fun i => (h i).1,fun i => (h i).2⟩,
    fun ⟨_,h,g⟩ i => ⟨h i,g i⟩⟩

def validBound (k : Nat) := 1+k*(6+k*10+5)

theorem Constraint.valid_cost (q : Constraint n d) (D : Board n d Bool) (t : Vector (Fin d) q.arity) :
    (q.valid D t).2 ≤ validBound q.arity := by
  apply Prim.every_cost _ (6+q.arity*10)
  intro i
  let v := q.scope.get i
  let a := t.get i
  let p (j : Fin q.arity) := Prim.seq (Prim.read q.scope j) fun u =>
    Prim.whenTrue (Prim.equal v u) fun _ => Prim.seq (Prim.read t j) (Prim.equal a)
  have hp (j) : (p j).2 ≤ 5 := by
    have h := Prim.whenTrue_cost (Prim.equal v (q.scope.get j)) (fun _ => Prim.seq (Prim.read t j) (Prim.equal a))
    exact Nat.add_le_add_left h 1
  have inn := Prim.every_cost p 5 hp
  have b := Prim.both_cost (atCell D (v,a)) (fun _ => Prim.every q.arity p)
  change 1+(1+(Prim.both (atCell D (v,a)) _).steps) ≤ _
  exact (Nat.add_le_add_left (Nat.add_le_add_left (b.trans (Nat.add_le_add_left inn 3)) 1) 1).trans_eq
    (by omega)

def Constraint.support (q : Constraint n d) (D : Board n d Bool) (i j : Fin q.arity) (a b : Fin d) :=
  Prim.anyList (fun t => Prim.both (q.valid D t) fun _ =>
    Prim.both (Prim.seq (Prim.read t i) (Prim.equal a)) fun _ =>
      Prim.seq (Prim.read t j) (Prim.equal b)) q.tuples

theorem Constraint.support_spec (q : Constraint n d) (D : Board n d Bool) (i j : Fin q.arity) (a b) :
    (q.support D i j a b).1 = true ↔
      ∃ t, q.table.Valid (domainSet D) t ∧ t i = a ∧ t j = b := by
  rw [Constraint.support, Prim.anyList_spec]
  simp only [Prim.both_spec]
  change (∃ t ∈ q.tuples, (q.valid D t).1 = true ∧ (Prim.equal a (t.get i)).1 = true ∧
    (Prim.equal b (t.get j)).1 = true) ↔ _
  simp only [Prim.equal_spec]
  constructor
  · rintro ⟨t, ht, ok, hi, hj⟩
    exact ⟨t.get, (q.valid_spec D t ht).mp ok, hi.symm, hj.symm⟩
  · rintro ⟨f,ok,hi,hj⟩
    obtain ⟨t, ht, same⟩ := List.mem_map.mp (List.mem_toFinset.mp ok.1)
    subst f
    exact ⟨t, ht, (q.valid_spec D t ht).mpr ok, hi.symm, hj.symm⟩

def supportBound (k r : Nat) := 1+r*(validBound k+10)

theorem Constraint.support_cost (q : Constraint n d) (D : Board n d Bool) (i j : Fin q.arity) (a b) :
    (q.support D i j a b).2 ≤ supportBound q.arity q.tuples.length := by
  apply Prim.anyList_cost _ _ (validBound q.arity+6)
  intro t
  let left := Prim.seq (Prim.read t i) (Prim.equal a)
  let right := Prim.seq (Prim.read t j) (Prim.equal b)
  have two : (Prim.both left (fun _ => right)).2 ≤ 5 := Prim.both_cost .. 
  exact (Prim.both_cost _ _).trans ((Nat.add_le_add (Nat.add_le_add_right (q.valid_cost D t) 1) two).trans_eq (by omega))

def Constraint.checkPair (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :=
  Prim.every q.arity fun i =>
    Prim.whenTrue (Prim.seq (Prim.read q.scope i) (Prim.equal x.1)) fun _ =>
      Prim.every q.arity fun j =>
        Prim.whenTrue (Prim.seq (Prim.read q.scope j) (Prim.equal y.1)) fun _ =>
          q.support D i j x.2 y.2

theorem Constraint.checkPair_spec (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :
    (q.checkPair D x y).1 = true ↔ ∀ i j, q.table.scope i = x.1 → q.table.scope j = y.1 →
      ∃ t, q.table.Valid (domainSet D) t ∧ t i = x.2 ∧ t j = y.2 := by
  simp only [Constraint.checkPair, Prim.every_spec, Prim.whenTrue_spec, Constraint.support_spec]
  change (∀ i, (Prim.equal x.1 (q.scope.get i)).1 = true → ∀ j,
    (Prim.equal y.1 (q.scope.get j)).1 = true → _) ↔ _
  simp only [Prim.equal_spec]
  exact ⟨fun h i j hi hj => h i hi.symm j hj.symm, fun h i hi j hj => h i j hi.symm hj.symm⟩

def checkBound (k r : Nat) := 1+k*(4+k*(3+supportBound k r+5)+5)

theorem Constraint.checkPair_cost (q : Constraint n d) (D : Board n d Bool) (x y : Point n d) :
    (q.checkPair D x y).2 ≤ checkBound q.arity q.tuples.length := by
  let B := supportBound q.arity q.tuples.length
  apply Prim.every_cost _ (4+q.arity*(3+B+5))
  intro i
  apply (Prim.whenTrue_cost _ _).trans
  change 3+_ ≤ _
  refine (Nat.add_le_add_left (Prim.every_cost _ (3+B) ?_) 3).trans_eq (by omega)
  intro j
  exact (Prim.whenTrue_cost _ _).trans (Nat.add_le_add_left (q.support_cost D i j _ _) 3)

def seedTest (qs : Vector (Constraint n d) m) (D : Board n d Bool) (x y : Point n d) :=
  Prim.both (atCell D x) fun _ => Prim.both (atCell D y) fun _ =>
    Prim.both (Prim.whenTrue (Prim.equal x.1 y.1) fun _ => Prim.equal x.2 y.2) fun _ =>
      Prim.allVec qs fun q => q.checkPair D x y

def seed (qs : Vector (Constraint n d) m) (D : Board n d Bool) :=
  tabPairs n d (seedTest qs D)

private theorem seed_mem {J V A : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    (qs : J → Table V A) (D : Domains V A) (x y : V × A) :
    (x,y) ∈ pairSeed qs D ↔ (x ∈ D ∧ y ∈ D) ∧ PairAllowed qs D x y := by
  exact Finset.mem_filter.trans (and_congr_left' Finset.mem_product)

theorem seed_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    pairSet (seed qs D).1 = pairSeed (fun i => (qs.get i).table) (domainSet D) := by
  ext ⟨x,y⟩
  simp only [pairSet_mem, seed, pairAt_tab, seedTest, Prim.both_spec, Prim.whenTrue_spec,
    Prim.equal_spec, Prim.allVec_spec, Constraint.checkPair_spec, seed_mem, domain_mem, PairAllowed]
  tauto

def diagonal (D : Board n d Bool) (R : PairBoard n d) :=
  board n d fun z => Prim.both (atCell D z) fun _ => pairAt R z z

def pass (qs : Vector (Constraint n d) m) (D : Board n d Bool) := do
  let R ← seed qs D
  let C ← closePairs R
  diagonal D C

theorem diagonal_spec (D : Board n d Bool) (R : PairBoard n d) :
    domainSet (diagonal D R).1 = (domainSet D).filter (fun z => (z,z) ∈ pairSet R) := by
  ext z
  rw [Finset.mem_filter, domain_mem, domain_mem, pairSet_mem]
  change (atCell (board n d _).1 z).1 = true ↔ _
  rw [at_board, Prim.both_spec]

theorem pass_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    domainSet (pass qs D).1 = (cyclePass (fun i => (qs.get i).table) (domainSet D)).1 := by
  change domainSet (diagonal D (closePairs (seed qs D).1).1).1 = _
  rw [diagonal_spec]
  simp only [closePairs_spec, seed_spec]
  rfl

def cycle (qs : Vector (Constraint n d) m) (D : Board n d Bool) := do
  let states ← Prim.mul n d
  Prim.iterate (pass qs) states D

theorem cycle_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    domainSet (cycle qs D).1 = (cyclePrune (fun i => (qs.get i).table) (domainSet D)).1 := by
  change domainSet (Prim.iterate (pass qs) (n*d) D).1 = _
  apply bounded_descent (pass qs) domainSet _ (cyclePass_subset _) (pass_spec qs)
  simpa using (domainSet D).card_le_univ

end ZhukCSP.Stored
