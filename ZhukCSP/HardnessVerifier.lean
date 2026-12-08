import ZhukCSP.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange

namespace ZhukCSP

/-- Indexed input with explicit variables, numbered rows and constant-time row access. -/
def indexedInstance (rows : Fin m → Atom S (Fin n)) : Instance S (Fin n) :=
  { Row := Fin m, atom := rows }

/-- Extensional representation of a fixed template; a table entry is compared
to a scope by reading at most one certificate value per coordinate. -/
structure RelationTables (T : Template S A) where
  table : (r : S.Sym) → List (Tuple A (S.ar r))
  spec : ∀ r x, x ∈ table r ↔ T.rel r x

noncomputable def finiteRelationTables [Fintype A] (T : Template S A) : RelationTables T := by
  classical
  let e r := Fintype.equivFin {x // T.rel r x}
  refine ⟨fun r => List.ofFn (fun i => ((e r).symm i).val),fun r x => ?_⟩
  simp only [List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => h ▸ ((e r).symm i).property,fun h => ⟨e r ⟨x,h⟩,by simp⟩⟩

namespace RelationTables
variable {T : Template S A} (L : RelationTables T)

/-- Exhaustively compare one table row. The counter measures value
comparisons, including equality atoms, in this executable verifier. -/
def checkAtom [DecidableEq A] (s : Vector A n) : Atom S (Fin n) → Bool × Nat
  | .eq x y => (decide (s.get x = s.get y),1)
  | .rel r v =>
    let results := (L.table r).map fun t =>
      ((List.finRange (S.ar r)).map (fun j => decide (t j = s.get (v j)))).all id
    (results.any id,(L.table r).length * S.ar r)

theorem checkAtom_spec [DecidableEq A] (s : Vector A n) (a : Atom S (Fin n)) :
    (L.checkAtom s a).1 = true ↔ a.eval T s.get := by
  cases a with
  | eq x y => simp [checkAtom,Atom.eval]
  | rel r v =>
    simp only [checkAtom,List.any_map,List.any_eq_true,List.all_map,List.all_eq_true,
      List.mem_finRange,Function.comp_apply,id_eq,decide_eq_true_eq,true_implies,Atom.eval]
    exact ⟨fun ⟨t,h,e⟩ => (show t = s.get ∘ v from funext e) ▸ (L.spec _ _).1 h,fun h =>
      ⟨_,(L.spec _ _).2 h,fun _ => rfl⟩⟩

def verify [DecidableEq A] (s : Vector A n) (rows : Vector (Atom S (Fin n)) m) : Bool × Nat :=
  let checks := rows.toList.map (L.checkAtom s)
  (checks.all Prod.fst,(checks.map Prod.snd).sum)

theorem verify_spec [DecidableEq A] (s : Vector A n) (rows : Vector (Atom S (Fin n)) m) :
    (L.verify s rows).1 = true ↔ Solution T (indexedInstance rows.get) s.get := by
  change ((rows.toList.map _).all _) = true ↔ ∀ i : Fin m, _
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,L.checkAtom_spec]
  constructor
  · intro h i; apply h; exact List.getElem_mem (l := rows.toList) (n := i.val) (by simp)
  · intro h a ha
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem ha
    exact e ▸ h ⟨i,by simpa using hi⟩

theorem certificate_iff [DecidableEq A] (rows : Vector (Atom S (Fin n)) m) :
    Solvable T (indexedInstance rows.get) ↔ ∃ s : Vector A n, (L.verify s rows).1 = true := by
  constructor
  · rintro ⟨a,ha⟩
    have e : (Vector.ofFn a).get = a := funext (fun i => by change (Vector.ofFn a)[i.val] = _; simp)
    exact ⟨Vector.ofFn a,(L.verify_spec ..).2 (by rw [e]; exact ha)⟩
  · rintro ⟨s,hs⟩; exact ⟨s.get,(L.verify_spec ..).1 hs⟩

def comparisonBound (L : RelationTables T) :=
  1 + (Finset.univ : Finset S.Sym).sup (fun r => (L.table r).length * S.ar r)

theorem verify_cost [DecidableEq A] (s : Vector A n) (rows : Vector (Atom S (Fin n)) m) :
    (L.verify s rows).2 ≤ m * L.comparisonBound := by
  have per (a : Atom S (Fin n)) : (L.checkAtom s a).2 ≤ L.comparisonBound := by
    cases a with
    | eq => exact Nat.le_add_right ..
    | rel r _ => exact (Finset.le_sup (f := fun r => (L.table r).length * S.ar r)
        (Finset.mem_univ r)).trans (Nat.le_add_left ..)
  have bound (xs : List (Atom S (Fin n))) :
      ((xs.map (L.checkAtom s)).map Prod.snd).sum ≤ xs.length * L.comparisonBound := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (per a) ih).trans_eq (Nat.add_comm ..)
  simpa [verify] using bound rows.toList

end RelationTables
end ZhukCSP
