import ZhukCSP.PrimLinearOrigin
import ZhukCSP.PolyQuerySizes

namespace ZhukCSP.Stored
open Search PolyPreprocess PolySolve

/-- A variable-size vector carries its physical header when passed recursively. -/
structure Sized (α : Type) where
  count : Nat
  data : Vector α count

def Sized.push (s : Sized α) (a : α) : Prim (Sized α) := do
  let out ← Prim.push s.data a
  let len ← Prim.length out
  return ⟨len.val,out.cast len.property.symm⟩

def packListFrom : List α → Sized α → Prim (Sized α)
  | [], s => Prim.seq Prim.tag fun _ => Prim.ret s
  | a::rest, s => Prim.seq Prim.tag fun _ => Prim.seq (s.push a) fun t => Prim.call fun _ => packListFrom rest t

def packList (xs : List α) : Prim (Sized α) :=
  Prim.seq (Prim.emptyVec α) fun empty => packListFrom xs ⟨0,empty⟩

theorem packListFrom_value (xs : List α) (s : Sized α) :
    (packListFrom xs s).1.data.toList = s.data.toList ++ xs := by
  induction xs generalizing s with
  | nil => exact (List.append_nil _).symm
  | cons a xs ih =>
    change (packListFrom xs (s.push a).1).1.data.toList = _
    rw [ih]
    change (s.data.push a).toList ++ xs = _
    simp [Vector.toList_push]

theorem packList_value (xs : List α) : (packList xs).1.data.toList = xs :=
  packListFrom_value xs ⟨0,#v[]⟩

theorem packList_cost (xs : List α) : (packList xs).2 ≤ 2+xs.length*4 := by
  suffices go : ∀ s : Sized α, (packListFrom xs s).2 ≤ 1+xs.length*4 by
    have h := go ⟨0,#v[]⟩
    change 1+(packListFrom xs ⟨0,#v[]⟩).steps ≤ _
    omega
  induction xs with
  | nil => exact fun _ => Nat.le_refl 1
  | cons a xs ih =>
    intro s
    have h := ih (s.push a).1
    change 1+(2+(1+(packListFrom xs (s.push a).1).steps)) ≤ 1+(xs.length+1)*4
    omega

theorem network_toList (qs : Vector (Constraint n d) m) :
    network qs = qs.toList.map Constraint.table := by
  apply List.ext_getElem
  · simp [network]
  · intro i _ _
    simp [network,Vector.get]

theorem weakAt_bounds (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) (i : Fin m) {v}
    (h : v ∈ (weakAt (prepareWeakening w k) qs D b i).1) :
    v.arity ≤ k ∧ v.tuples.length ≤ (d+1)^k := by
  let q := qs.get i
  change v ∈ (weaken q D (((prepareWeakening w k).tree ⟨q.arity,Nat.lt_succ_of_le (b i)⟩).1)).1 at h
  rw [prepared_weakening_tree] at h
  exact weaken_output_bound q D w (b i) h

def weakVector (book : WeakeningBook d k) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :=
  Prim.seq (weakenAll book qs D b) packList

theorem weakVector_network (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :
    network (weakVector (prepareWeakening w k) qs D b).1.data = PolyWeakening.every w (domainSet D) (network qs) := by
  rw [network_toList]
  change (packList _).1.data.toList.map _ = _
  rw [packList_value,weakenAll_value]

theorem weakVector_bounded (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :
    Bounded (weakVector (prepareWeakening w k) qs D b).1.data k ((d+1)^k) := by
  let V := (weakVector (prepareWeakening w k) qs D b).1
  intro i
  have mem : V.data.get i ∈ V.data.toList := by
    exact List.mem_iff_get.mpr ⟨⟨i.val,by simpa only [Vector.length_toList] using i.isLt⟩,rfl⟩
  change V.data.get i ∈ (packList _).1.data.toList at mem
  rw [packList_value] at mem
  change V.data.get i ∈ (flattenBefore _ m _ []).1 at mem
  rw [flattenBefore_value] at mem
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil,List.mem_flatMap] at mem
  obtain ⟨j,_,hit⟩ := mem
  exact weakAt_bounds w qs D b j hit

private theorem weak_count (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :
    (weakenAll (prepareWeakening w k) qs D b).1.length ≤ m*PolyMeter.scopeTables d k := by
  have ar : PolyWeakening.ArityBound k (network qs) := by
    rintro q h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact b i
  have e := congrArg List.length (weakenAll_value w qs D b)
  simp only [List.length_map] at e
  rw [e]
  simpa only [network,List.length_ofFn] using PolyMeter.every_length (network qs) w (domainSet D) ar

theorem weakVector_count (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : ∀ i, (qs.get i).arity ≤ k) :
    (weakVector (prepareWeakening w k) qs D b).1.count ≤ m*PolyMeter.scopeTables d k := by
  let xs := (weakenAll (prepareWeakening w k) qs D b).1
  have eqn := congrArg List.length (packList_value xs)
  rw [Vector.length_toList] at eqn
  exact eqn.le.trans (weak_count w qs D b)

def weakVectorBound (m d k r : Nat) := (1+m*((3+weakeningBound d k r)+(1+weakeningWidth d k*3)+4))+
  (2+(m*PolyMeter.scopeTables d k)*4)

theorem weakVector_cost (w : Op (Fin d) a) (qs : Vector (Constraint n d) m) (D : Board n d Bool)
    (b : Bounded qs k r) : (weakVector (prepareWeakening w k) qs D (fun i => (b i).1)).2 ≤
      weakVectorBound m d k r := by
  apply Nat.add_le_add (weakenAll_cost w qs D b)
  apply (packList_cost _).trans
  exact Nat.add_le_add_left (Nat.mul_le_mul_right 4 (weak_count w qs D _)) 2

end ZhukCSP.Stored
