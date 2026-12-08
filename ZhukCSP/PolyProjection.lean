import ZhukCSP.SearchCuts
import ZhukCSP.ActiveComponents

namespace ZhukCSP.PolyProjection

open Search

def columns (q : Table (Fin n) (Fin d)) (keep : Fin n → Bool) :=
  (List.finRange q.arity).filter (fun i => keep (q.scope i))

def project (q : Table (Fin n) (Fin d)) (D : State n d) (keep : Fin n → Bool) :
    Table (Fin n) (Fin d) :=
  let col := columns q keep
  ⟨col.length,fun j => q.scope (col.get j),
    (q.rows.filter (q.Valid D)).image (fun t => t ∘ col.get)⟩

theorem project_spec (q : Table (Fin n) (Fin d)) (D : State n d) (keep : Fin n → Bool) (s) :
    (project q D keep).Satisfied s ↔
      ∃ t, q.Valid D t ∧ ∀ i, keep (q.scope i) = true → t i = s (q.scope i) := by
  constructor
  · intro h
    obtain ⟨t,ht,eqn⟩ := Finset.mem_image.mp h
    refine ⟨t,(Finset.mem_filter.mp ht).2,fun i hi => ?_⟩
    have mem : i ∈ columns q keep := List.mem_filter.mpr ⟨List.mem_finRange _,hi⟩
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact congrFun eqn j
  · rintro ⟨t,ht,h⟩
    exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht.1,ht⟩,
      funext (fun j => h _ (List.mem_filter.mp ((columns q keep).get_mem j)).2)⟩

def pairs (qs : Input n d) (D : State n d) := (pairClose (pairSeed (listNetwork qs) D)).1

/-- Keep a variable when *each* pin on the root excludes a value there.
All pin tests at the same root consequently use the very same projection. -/
def keep (R : PairState (Fin n) (Fin d)) (D : State n d) (u v : Fin n) : Bool :=
  decide (u = v ∨ ∀ a, (u,a) ∈ D → ∃ b, (v,b) ∈ D ∧ ((u,a),(v,b)) ∉ R)

def queryDom (R : PairState (Fin n) (Fin d)) (D : State n d) (u : Fin n) (a : Fin d) : State n d :=
  Finset.univ.filter (fun z => if keep R D u z.1 then ((u,a),z) ∈ R else z.2 = a)

theorem query_original {qs : Input n d} {D : State n d} {s} (hs : NetworkSolution (listNetwork qs) D s)
    (u : Fin n) :
    Sat (qs.map (fun q => project q D (keep (pairs qs D) D u))) (queryDom (pairs qs D) D u (s u)) := by
  let K := keep (pairs qs D) D u
  let y v := if K v then s v else s u
  refine ⟨y,fun v => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,fun j => ?_⟩
  · by_cases h : K v = true
    · change (if K v then ((u,s u),(v,y v)) ∈ pairs qs D else y v = s u)
      simpa only [h,ite_true,y,pairs] using
        pairClose_keeps _ s (pairSeed_solution _ hs) u v
    · simp [K,y,show keep (pairs qs D) D u v = false from Bool.eq_false_iff.mpr h]
  · let j' : Fin qs.length := ⟨j.val,by simpa using j.isLt⟩
    simp only [listNetwork,List.get_eq_getElem,List.getElem_map]
    change (project (qs.get j') D K).Satisfied y
    exact (project_spec ..).mpr ⟨s ∘ (qs.get j').scope,⟨hs.2 j',fun _ => hs.1 _,fun _ _ e => congrArg s e⟩,
      fun i hi => (ite_eq_left hi).symm⟩

/-- Transfer the fixed-point path guarantee through arbitrary column
projections, including repetitions and permutations. -/
theorem projected_connects {net : J → Table V A} [Fintype V] [Fintype J] [Fintype A]
    [DecidableEq V] [DecidableEq A] {D : Domains V A} {child : L → Table W A} {E : Domains W A}
    (f : W ↪ V) (rows : ∀ l, ∃ (r : J) (cols : Fin (child l).arity → Fin (net r).arity),
      (∀ i, f ((child l).scope i) = (net r).scope (cols i)) ∧
      ∀ t, (child l).Valid E t ↔ ∃ z, (net r).Valid D z ∧ t = z ∘ cols)
    {u v a b} (path : Walk child u v)
    (mem : ((f u,a),(f v,b)) ∈ (pairClose (pairSeed net D)).1)
    (dom : ∀ u a, (u,a) ∈ E ↔ (f u,a) ∈ D) : path.Connects E a b := by
  have spec := pairClose_spec (pairSeed net D)
  induction path generalizing b with
  | nil =>
    have h := Finset.mem_filter.mp (spec.2.1 mem)
    exact ⟨h.2.1 rfl,(dom _ _).mpr (Finset.mem_product.mp h.1).1⟩
  | step l i j p ih =>
    obtain ⟨r,col,scope,eqn⟩ := rows l
    have hp := (Finset.mem_filter.mp (spec.1.symm ▸ mem)).2
    obtain ⟨c,hc,hb⟩ := hp (f ((child l).scope i))
    obtain ⟨z,hz,hi,hj⟩ := (Finset.mem_filter.mp (spec.2.1 hb)).2.2 r (col i) (col j)
      (scope i).symm (scope j).symm
    refine ⟨z ∘ col,(eqn _).mpr ⟨z,hz,rfl⟩,?_,hj⟩
    change p.Connects E a (z (col i)); rw [hi]; exact ih hc

end ZhukCSP.PolyProjection
