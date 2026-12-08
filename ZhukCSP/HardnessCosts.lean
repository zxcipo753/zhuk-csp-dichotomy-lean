import ZhukCSP.HardnessEmission

namespace ZhukCSP

namespace RelationTables

/-- Charge one visit per constraint, candidate table tuple, and coordinate
comparison. An equality constraint has one visit and one comparison. -/
def scanAtom [DecidableEq A] {T : Template S A} (L : RelationTables T) (s : Vector A n)
    (c : Atom S (Fin n)) : Bool × Nat :=
  let (v,k) := L.checkAtom s c
  (v,1 + k + match c with | .eq _ _ => 0 | .rel r _ => (L.table r).length)

def scan [DecidableEq A] {T : Template S A} (L : RelationTables T) (s : Vector A n)
    (rows : Vector (Atom S (Fin n)) m) : Bool × Nat :=
  let visits := rows.toList.map (L.scanAtom s)
  (visits.all Prod.fst,(visits.map Prod.snd).sum)

def scanBound {T : Template S A} (L : RelationTables T) :=
  2 + Finset.univ.sup (fun r => (L.table r).length * (S.ar r + 1))

theorem scan_spec [DecidableEq A] {T : Template S A} (L : RelationTables T)
    (s : Vector A n) (rows : Vector (Atom S (Fin n)) m) :
    (L.scan s rows).1 = (L.verify s rows).1 ∧ (L.scan s rows).2 ≤ m * L.scanBound := by
  constructor
  · simp [scan,verify,scanAtom,List.all_map,Function.comp_def]
  · have per (c : Atom S (Fin n)) : (L.scanAtom s c).2 ≤ L.scanBound := by
      cases c with
      | eq => exact Nat.le_add_right ..
      | rel r _ =>
        have h := Finset.le_sup (f := fun r => (L.table r).length * (S.ar r + 1)) (Finset.mem_univ r)
        simp only [Nat.mul_add,Nat.mul_one] at h
        dsimp [scanAtom,checkAtom,scanBound]; simp only [Nat.mul_add,Nat.mul_one]; omega
    have bound (l : List (Atom S (Fin n))) :
        ((l.map (L.scanAtom s)).map Prod.snd).sum ≤ l.length * L.scanBound := by
      induction l with
      | nil => simp
      | cons c l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        exact (Nat.add_le_add (per c) ih).trans_eq (Nat.add_comm ..)
    simpa [scan] using bound rows.toList

end RelationTables
namespace GadgetProgram

variable [Fintype A] (G : GadgetProgram (pinSig S A) U) (P : PinTable S A)

/-- In the indexed table model, each iteration decodes one output row and
reads one fixed instruction or fact. Constraint blocks also read one input
row. The remaining visits write the tag and materialize the scope. -/
def measuredRow (input : Vector (Atom U (Fin n)) m) (i : Fin (G.rowCount P n m)) :
    Atom S (Fin (G.variableCount n m)) × Nat :=
  let tag := (G.rowNumber P n m).symm i
  let c := ((G.emit P input tag).map (G.outputNumber P n m)).tabulate
  let reads := match tag with | .inl (.inr _,_) => 3 | _ => 2
  (c,reads + atomWrites c)

def measuredCompile (input : Vector (Atom U (Fin n)) m) :=
  let rows := Vector.ofFn (G.measuredRow P input)
  (rows.map Prod.fst,(rows.toList.map Prod.snd).sum)

theorem measured_compile_spec (input : Vector (Atom U (Fin n)) m) :
    (G.measuredCompile P input).1 = G.compile P input ∧
    (G.measuredCompile P input).2 ≤ G.rowCount P n m * (6 + Finset.univ.sup S.ar) := by
  constructor
  · apply Vector.ext; intro i hi; simp [measuredCompile,measuredRow,compile]
  · have per (i) : (G.measuredRow P input i).2 ≤ 6 + Finset.univ.sup S.ar := by
      let t := (G.rowNumber P n m).symm i
      let c := ((G.emit P input t).map (G.outputNumber P n m)).tabulate
      have writes : atomWrites c ≤ 3 + Finset.univ.sup S.ar := by
        cases c with
        | eq => exact Nat.le_add_right ..
        | rel r _ => have := Finset.le_sup (f := S.ar) (Finset.mem_univ r); dsimp [atomWrites]; omega
      have readBound : (match t with | .inl (.inr _,_) => 3 | _ => 2) ≤ 3 := by
        rcases t with ⟨(_ | _),_⟩ | _ <;> simp
      exact (Nat.add_le_add readBound writes).trans_eq (by omega)
    let l := (Vector.ofFn (G.measuredRow P input)).toList
    have cap : ∀ x ∈ l, x.2 ≤ 6 + Finset.univ.sup S.ar := by
      intro x hx
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem hx
      have bound := per ⟨i,by simpa [l] using hi⟩
      rw [← e]
      simpa [l] using bound
    have sumBound (v : List (Atom S (Fin (G.variableCount n m)) × Nat))
        (h : ∀ x ∈ v, x.2 ≤ 6 + Finset.univ.sup S.ar) :
        (v.map Prod.snd).sum ≤ v.length * (6 + Finset.univ.sup S.ar) := by
      induction v with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        exact (Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))).trans_eq
          (Nat.add_comm ..)
    simpa [l,measuredCompile] using sumBound l cap

end GadgetProgram
end ZhukCSP
