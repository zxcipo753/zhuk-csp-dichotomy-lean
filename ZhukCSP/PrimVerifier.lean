import ZhukCSP.PrimTime
import ZhukCSP.PolyExplicitInput
import ZhukCSP.HardnessEncoding

namespace ZhukCSP.Stored
open PolyExplicit

variable {S : Signature} {t d n m : Nat} {symbols : Fin t ≃ S.Sym}

/-- A fixed dictionary of stored tuples, addressed by the numeric symbol on the input.
The tag equality is used only to type the tuple coordinates. -/
structure Book (symbols : Fin t ≃ S.Sym) (d : Nat) where
  entries : Vector ((i : Fin t) × List (Vector (Fin d) (S.ar (symbols i)))) t
  tag : ∀ i, (entries.get i).1 = i

def Book.fetch (B : Book symbols d) (i : Fin t) : Prim (List (Vector (Fin d) (S.ar (symbols i)))) :=
  Prim.seqEq (Prim.readOperand B.entries i) fun e h =>
    Prim.ret (cast (congrArg (fun j => List (Vector (Fin d) (S.ar (symbols j))))
      ((congrArg Sigma.fst h).trans (B.tag i))) e.2)

def Book.Exact (B : Book symbols d) (T : Template S (Fin d)) : Prop :=
  ∀ i v, (∃ w ∈ (B.fetch i).1, w.get = v) ↔ T.rel (symbols i) v

theorem get_ofFn (f : Fin k → α) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  simp

def Book.ofLists (tables : (i : Fin t) → List (Vector (Fin d) (S.ar (symbols i)))) :
    Book symbols d where
  entries := Vector.ofFn (fun i => ⟨i, tables i⟩)
  tag i := congrArg Sigma.fst (get_ofFn _ i)

theorem Book.fetch_ofLists (tables : (i : Fin t) → List (Vector (Fin d) (S.ar (symbols i))))
    (i : Fin t) : ((Book.ofLists tables).fetch i).1 = tables i := by
  let entry (i : Fin t) : (j : Fin t) × List (Vector (Fin d) (S.ar (symbols j))) := ⟨i,tables i⟩
  have unpack (e : (j : Fin t) × List (Vector (Fin d) (S.ar (symbols j)))) (h : e = entry i) :
      cast (congrArg (fun j => List (Vector (Fin d) (S.ar (symbols j))))
        (congrArg Sigma.fst h)) e.2 = tables i := by cases h; rfl
  exact unpack _ (get_ofFn entry i)

theorem exists_book (symbols : Fin t ≃ S.Sym) (T : Template S (Fin d)) :
    ∃ B : Book symbols d, B.Exact T := by
  let L := finiteRelationTables T
  let table (i : Fin t) := (L.table (symbols i)).map Vector.ofFn
  refine ⟨Book.ofLists table, fun i v => ?_⟩
  rw [Book.fetch_ofLists, ← L.spec]
  simp only [table, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [show (Vector.ofFn x).get = x from funext (get_ofFn x)] using hx
  · intro hv
    exact ⟨_, ⟨v, hv, rfl⟩, funext (get_ofFn v)⟩

/-- Compare the assignment on one materialized scope with one stored tuple. -/
def tupleMatch (s : Vector (Fin d) n) (v : Vector (Fin n) k) (w : Vector (Fin d) k) : Prim Bool :=
  Prim.seq (Prim.length v) fun size =>
    Prim.allBelow (fun i => do
      let x ← Prim.read v i
      let a ← Prim.read s x
      let b ← Prim.read w i
      Prim.equal a b) size.val (Nat.le_of_eq size.property)

theorem tupleMatch_spec (s : Vector (Fin d) n) (v : Vector (Fin n) k) (w : Vector (Fin d) k) :
    (tupleMatch s v w).1 = true ↔ w.get = s.get ∘ v.get := by
  change (Prim.allBelow _ v.toArray.size (Nat.le_of_eq v.size_toArray)).1 = true ↔ _
  rw [Prim.allBelow_spec]
  simp only [v.size_toArray, Fin.is_lt, forall_const]
  change (∀ i, ((s.get (v.get i)).val == (w.get i).val) = true) ↔ _
  simp only [beq_iff_eq]
  exact ⟨fun h => funext (fun i => Fin.ext (h i).symm),
    fun h i => congrArg Fin.val (congrFun h i).symm⟩

theorem tupleMatch_cost (s : Vector (Fin d) n) (v : Vector (Fin n) k) (w : Vector (Fin d) k) :
    (tupleMatch s v w).2 ≤ 2 + k * 9 := by
  let test (i : Fin k) := do
    let x ← Prim.read v i
    let a ← Prim.read s x
    let b ← Prim.read w i
    Prim.equal a b
  have h := Prim.allBelow_cost test k (Nat.le_refl k) 4 (fun _ => Nat.le_refl 4)
  change 1 + (Prim.allBelow test v.toArray.size _).steps ≤ _
  simp only [v.size_toArray]
  omega

def Book.check (B : Book symbols d) (s : Vector (Fin d) n) (r : Row symbols n) : Prim Bool := do
  let _ ← Prim.tag
  match r with
  | .eq x y =>
    let a ← Prim.readOperand s x
    let b ← Prim.readOperand s y
    Prim.equal a b
  | .rel i v =>
    let tuples ← B.fetch i
    Prim.anyList (tupleMatch s v) tuples

theorem Book.check_spec (B : Book symbols d) {T : Template S (Fin d)} (exactB : B.Exact T)
    (s : Vector (Fin d) n) (r : Row symbols n) :
    (B.check s r).1 = true ↔ r.atom.eval T s.get := by
  cases r with
  | eq x y =>
    change ((s.get x).val == (s.get y).val) = true ↔ s.get x = s.get y
    simp [Fin.ext_iff]
  | rel i v =>
    change (Prim.anyList (tupleMatch s v) (B.fetch i).1).1 = true ↔ T.rel (symbols i) (s.get ∘ v.get)
    rw [Prim.anyList_spec]
    simpa only [tupleMatch_spec] using exactB i (s.get ∘ v.get)

def Book.rowBound (B : Book symbols d) : Nat :=
  6 + (Finset.univ : Finset (Fin t)).sup fun i =>
    ((B.fetch i).1).length * (2 + S.ar (symbols i) * 9 + 4)

theorem Book.check_cost (B : Book symbols d) (s : Vector (Fin d) n) (r : Row symbols n) :
    (B.check s r).2 ≤ B.rowBound := by
  cases r with
  | eq x y => exact Nat.le_add_right 6 _
  | rel i v =>
    have listCost := Prim.anyList_cost (tupleMatch s v) (B.fetch i).1 _ (tupleMatch_cost s v)
    have term := Finset.le_sup (s := (Finset.univ : Finset (Fin t)))
      (f := fun j => ((B.fetch j).1).length * (2 + S.ar (symbols j)*9+4)) (Finset.mem_univ i)
    change 1 + (2 + (Prim.anyList (tupleMatch s v) (B.fetch i).1).steps) ≤ 6 + _
    omega

/-- The verifier reads the row vector, assignment vector and fixed dictionary in place. -/
def Book.verify (B : Book symbols d) (s : Vector (Fin d) n) (xs : Vector (Row symbols n) m) : Prim Bool :=
  Prim.allVec xs (B.check s)

theorem Book.verify_spec (B : Book symbols d) {T : Template S (Fin d)} (exactB : B.Exact T)
    (s : Vector (Fin d) n) (xs : Vector (Row symbols n) m) :
    (B.verify s xs).1 = true ↔ Solution T (instanceOf xs) s.get := by
  simp only [Book.verify, Prim.allVec_spec, B.check_spec exactB]
  rfl

theorem Book.verify_cost (B : Book symbols d) (s : Vector (Fin d) n) (xs : Vector (Row symbols n) m) :
    (B.verify s xs).2 ≤ 2 + m * (B.rowBound + 6) :=
  Prim.allVec_cost xs _ _ (B.check_cost s)

theorem Book.certificate (B : Book symbols d) {T : Template S (Fin d)} (exactB : B.Exact T)
    (xs : Vector (Row symbols n) m) :
    Solvable T (instanceOf xs) ↔ ∃ s : Vector (Fin d) n, (B.verify s xs).1 = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Vector.ofFn a, (B.verify_spec exactB ..).2 ?_⟩
    simpa only [show (Vector.ofFn a).get = a from funext (get_ofFn a)] using ha
  · rintro ⟨s, hs⟩
    exact ⟨_, (B.verify_spec exactB ..).1 hs⟩

/-- A fixed numeric tuple dictionary verifies a carrier-index certificate in linear time. -/
def HasStoredNPCertificate [Fintype A] (symbols : Fin t ≃ S.Sym) (T : Template S A) : Prop :=
  ∃ B : Book symbols (Fintype.card A), ∀ {n m} (xs : Vector (Row symbols n) m),
      (Solvable T (instanceOf xs) ↔ ∃ s, (B.verify s xs).1 = true) ∧
      ∀ s, (B.verify s xs).2 ≤ 2 + m * (B.rowBound + 6)

theorem finite_stored_np_certificate [Fintype A] (T : Template S A) (symbols : Fin t ≃ S.Sym) :
    HasStoredNPCertificate symbols T := by
  let e := Fintype.equivFin A
  obtain ⟨B, h⟩ := exists_book symbols (numberedTemplate T e)
  exact ⟨B, fun xs => ⟨(numbered_solvable T e _).symm.trans (B.certificate h xs),
    fun s => B.verify_cost s xs⟩⟩

end ZhukCSP.Stored
