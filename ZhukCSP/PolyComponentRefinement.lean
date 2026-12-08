import ZhukCSP.PolyPullbackEquation

namespace ZhukCSP.PolyLaws.Parameters

open Search Gaussian PolyCoordinate PolyCheckTuple PolyIrreducibility PolyMixed PolyWeakening
variable {w : Op (Fin d) (m+2)} {D : State n d} {P : Parameters w D}
local instance (i : Fin P.blocks) : Fact (P.p i).Prime := ⟨P.prime i⟩

/-- Mark an infeasible block by the scalar equation zero equals one. -/
def Layout.rows (L : Layout P) (i : Fin P.blocks) :
    Option (List (Row (ZMod (P.p i)) (L.width i))) → List (Row (ZMod (P.p i)) (P.dim i))
  | some rs => rs.map (L.pull i)
  | none => [⟨Vector.replicate _ 0,1⟩]

theorem Layout.rows_spec (L : Layout P) (hp : PolySolve.scalarOK P) (i : Fin P.blocks)
    (rs : Option (List (Row (ZMod (P.p i)) (L.width i)))) (x : Space P.p P.dim) :
    Satisfies (L.rows i rs) (x i) ↔ ∃ a ∈ rs, Satisfies a (L.output x i) := by
  cases rs with
  | none => simp [Layout.rows,Satisfies,Row.dot,Vector.get]
  | some rs =>
    simp only [Layout.rows,Satisfies,List.forall_mem_map,Option.mem_some_iff,exists_eq_left']
    exact forall_congr' fun r => imp_congr_right fun _ => L.pull_iff hp i r x

/-- Recover the equations of the nonlinked weakened instance directly in
the current parameter coordinates, including after earlier affine cuts. -/
def Layout.componentSystem (L : Layout P) (sub : Subsolver n d) (qs : Input n d) (u : Fin n) :=
  let res := findMixed L.scalar sub qs D u
  (res.1,(List.finRange P.blocks).flatMap fun i => (L.rows i (res.2 i)).map
    (fun r => (⟨i,r⟩ : Learned P.p P.dim)))

theorem Layout.system_iff (L : Layout P) (hp : PolySolve.scalarOK P) (sub : Subsolver n d)
    (qs : Input n d) (u : Fin n) (split : PolyNonlinked.canSplit qs D u = true)
    (cl : PolySolve.ClosedInput w qs) (idem : Idempotent w)
    (ok : ∀ mask, UsesMask L.scalar mask → ∀ a, (u,a) ∈ D → let E := part qs D mask (u,a)
      sub qs E = true ↔ Sat qs E) (x) :
    let ans := L.componentSystem sub qs u
    (ans.1 = true ∧ ∀ r ∈ ans.2, Accepts r x) ↔ P.Lifts qs x := by
  have mixed := findMixed_queries L.scalar P.distinct sub qs D u split (L.image_heap qs cl idem) ok (L.output x)
  dsimp only [Layout.componentSystem]
  apply Iff.trans _ (mixed.trans (L.image_iff qs x))
  apply and_congr_right'
  simp only [List.forall_mem_flatMap,List.mem_finRange,true_implies,List.forall_mem_map]
  exact forall_congr' (fun i => L.rows_spec hp i _ x)

/-- A rejected point either violates a recovered row or the entire
component system is infeasible. -/
def Layout.refineAt (L : Layout P) (sub : Subsolver n d) (qs : Input n d) (u : Fin n)
    (t : Space P.p P.dim) : Refinement P.p P.dim :=
  let ans := L.componentSystem sub qs u
  if ans.1 then match ans.2.find? (fun r => decide (r.2.dot (t r.1) ≠ r.2.rhs)) with
    | some row => .cut row t
    | none => .full
  else .empty

theorem Layout.refineAt_spec (L : Layout P) (hp : PolySolve.scalarOK P) (sub : Subsolver n d)
    (qs : Input n d) (u : Fin n) (split : PolyNonlinked.canSplit qs D u = true)
    (cl : PolySolve.ClosedInput w qs) (idem : Idempotent w)
    (ok : ∀ mask, UsesMask L.scalar mask → ∀ a, (u,a) ∈ D → let E := part qs D mask (u,a)
      sub qs E = true ↔ Sat qs E) (t) (miss : ¬ P.Lifts qs t) :
    match L.refineAt sub qs u t with
    | .empty => ∀ x, ¬ P.Lifts qs x
    | .full => False
    | .cut row bad => (∀ x, P.Lifts qs x → Accepts row x) ∧ ¬ Accepts row bad := by
  have spec := L.system_iff hp sub qs u split cl idem ok
  by_cases live : (L.componentSystem sub qs u).1 = true
  · simp only [Layout.refineAt,live,ite_true]
    generalize rowEq : (L.componentSystem sub qs u).2.find? (fun r => decide (r.2.dot (t r.1) ≠ r.2.rhs)) = row
    cases row with
    | some row =>
      have bad := List.find?_some (p := fun r : Learned P.p P.dim => decide (r.2.dot (t r.1) ≠ r.2.rhs)) rowEq
      exact ⟨fun x hx => ((spec x).mpr hx).2 row (List.mem_of_find?_eq_some rowEq),
        (of_decide_eq_true bad : row.2.dot (t row.1) ≠ row.2.rhs)⟩
    | none =>
      apply miss ((spec t).mp ⟨live,?_⟩)
      intro r hr; by_contra bad
      exact (List.find?_eq_none.mp rowEq r hr) (decide_eq_true bad)
  · simp only [Layout.refineAt,live]
    exact fun x hx => live ((spec x).mpr hx).1

end ZhukCSP.PolyLaws.Parameters
