import ZhukCSP.PolyBitScans

namespace ZhukCSP.PolyBitScans

open Search

/-- Test a binary implication, reading the consequent only when needed. -/
def agrees (v u : Fin n) (a b : Fin d) : Bool × Nat :=
  let same := indexEq v u
  if same.1 then let result := indexEq a b; (result.1,same.2+1+result.2)
  else (true,same.2+1)

theorem agrees_ok (v u : Fin n) (a b : Fin d) :
    (agrees v u a b).1 = true ↔ (v = u → a = b) := by
  simp only [agrees]; split <;> simp_all [indexEq_ok]

def member (D : State n d) (z : Fin n × Fin d) := any D fun t =>
  let v := indexEq t.1 z.1
  if v.1 then let a := indexEq t.2 z.2; (a.1,v.2+1+a.2) else (false,v.2+1)

theorem member_ok (D : State n d) (z) : (member D z).1 = true ↔ z ∈ D := by
  rw [member,any_ok]
  have item (t : Fin n × Fin d) :
      (if (indexEq t.1 z.1).1 then ((indexEq t.2 z.2).1,(indexEq t.1 z.1).2+1+(indexEq t.2 z.2).2)
        else (false,(indexEq t.1 z.1).2+1)).1 = true ↔ t = z := by
    split <;> simp_all [indexEq_ok,Prod.ext_iff]
  simp only [item,exists_eq_right]

def sameDomain (D E : State n d) :=
  let left := all D (member E)
  if left.1 then let right := all E (member D); (right.1,left.2+1+right.2)
  else (false,left.2+1)

theorem sameDomain_ok (D E : State n d) : (sameDomain D E).1 = true ↔ D = E := by
  simp only [sameDomain]; split
  · rename_i h
    rw [all_ok] at h ⊢; simp only [member_ok] at h ⊢
    exact ⟨fun g => Finset.Subset.antisymm h g,fun e => e ▸ Finset.Subset.refl _⟩
  · rename_i miss; simp only [all_ok,member_ok] at miss
    simp only [Bool.false_eq_true,false_iff]; rintro rfl; exact miss (Finset.Subset.refl _)

def tiny (D : State n d) :=
  all D fun z => all D fun t => agrees z.1 t.1 z.2 t.2

theorem tiny_ok (D : State n d) : (tiny D).1 = true ↔ PolySolve.largest D ≤ 1 := by
  simp only [tiny,all_ok,agrees_ok,PolySolve.largest,Finset.sup_le_iff,Finset.mem_univ,true_implies,
    Finset.card_le_one,fibre,Finset.mem_filter,true_and]
  constructor
  · intro h v a ha b hb; exact h (v,a) ha (v,b) hb rfl
  · rintro h ⟨v,a⟩ ha ⟨u,b⟩ hb e; cases e; exact h v a ha b hb

def rowTest (D : State n d) (q : Table (Fin n) (Fin d)) := any q.rows fun t =>
  let dom := all Finset.univ fun i => member D (q.scope i,t i)
  if dom.1 then
    let eqs := all Finset.univ fun i => all Finset.univ fun j => agrees (q.scope i) (q.scope j) (t i) (t j)
    (eqs.1,dom.2+1+eqs.2)
  else (false,dom.2+1)

theorem rowTest_ok (D : State n d) (q : Table (Fin n) (Fin d)) :
    (rowTest D q).1 = true ↔ ∃ t, q.Valid D t := by
  unfold rowTest; rw [any_ok]; apply exists_congr; intro t
  simp only [Table.Valid]
  split <;> simp_all [all_ok,member_ok,agrees_ok]

def liveRows (D : State n d) : Input n d → Bool × Nat
  | [] => (true,1)
  | q::qs =>
    let z := rowTest D q
    if z.1 then let tail := liveRows D qs; (tail.1,z.2+2+tail.2) else (false,z.2+2)

theorem liveRows_ok (D : State n d) (qs : Input n d) :
    (liveRows D qs).1 = true ↔ ∀ q ∈ qs, ∃ t, q.Valid D t := by
  induction qs with
  | nil => simp [liveRows]
  | cons q qs ih => simp only [liveRows]; split <;> simp_all [rowTest_ok]

def live (qs : Input n d) (D : State n d) :=
  let dom := all Finset.univ fun v => any D fun z => indexEq z.1 v
  if dom.1 then let rs := liveRows D qs; (rs.1,dom.2+1+rs.2) else (false,dom.2+1)

theorem live_ok (qs : Input n d) (D : State n d) : (live qs D).1 = locallyInhabited qs D := by
  have cover (v : Fin n) : (∃ z ∈ D, z.1 = v) ↔ ∃ a, (v,a) ∈ D :=
    ⟨fun ⟨⟨_,a⟩,h,rfl⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨(v,a),h,rfl⟩⟩
  apply Bool.eq_iff_iff.mpr; simp only [live]; split <;>
    simp_all [locallyInhabited,all_ok,any_ok,indexEq_ok,liveRows_ok,List.all_eq_true]

end ZhukCSP.PolyBitScans
