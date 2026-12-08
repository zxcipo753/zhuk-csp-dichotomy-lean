import ZhukCSP.PrimBacksub
import ZhukCSP.PrimVerifier
import ZhukCSP.AffineCSP

namespace ZhukCSP.StoredGaussian
open Gaussian PolyExplicit Prim
variable {S : Signature} {symbols : Fin t ≃ S.Sym}

/-- One equation per symbol, with equality available as a logical row. -/
structure Equations {S : Signature} (symbols : Fin t ≃ S.Sym) (p : Nat) where
  entries : Vector ((i : Fin t) × Gaussian.Row (Scalar p) (S.ar (symbols i))) t
  tag : ∀ i, (entries.get i).1 = i
  equality : Gaussian.Row (Scalar p) 2

def Equations.fetch (E : Equations symbols p) (i : Fin t) : Prim (Gaussian.Row (Scalar p) (S.ar (symbols i))) :=
  Prim.seqEq (Prim.readOperand E.entries i) fun e h =>
    Prim.ret (cast (congrArg (fun j => Gaussian.Row (Scalar p) (S.ar (symbols j)))
      ((congrArg Sigma.fst h).trans (E.tag i))) e.2)

def Equations.Exact [_root_.Fact (p+1).Prime] (E : Equations symbols p) (T : Template S (Scalar p)) :=
  (∀ i v, (E.fetch i).1.dot v = (E.fetch i).1.rhs ↔ T.rel (symbols i) v) ∧
  (∀ x : Tuple (Scalar p) 2, E.equality.dot x = E.equality.rhs ↔ x 0 = x 1)

def scatterStored (F : FieldBook p) (scope : Vector (Fin n) k) (q : Gaussian.Row (Scalar p) k) :
    Prim (Gaussian.Row (Scalar p) n) := do
  let len ← Prim.length scope
  let coeff ← Prim.tabulate n fun j =>
    sumPrefix F (fun i => do
      let v ← Prim.read scope i
      let e ← Prim.equal v j
      Prim.branch e (fun _ => Prim.read q.coeff i) (fun _ => Prim.ret 0))
      len.val (Nat.le_of_eq len.property)
  let b ← Prim.load q.rhs
  return ⟨coeff,b⟩

theorem scatterStored_value [_root_.Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact) (scope : Vector (Fin n) k)
    (q : Gaussian.Row (Scalar p) k) : (scatterStored F scope q).1 = scatter scope.get q := by
  let cell (j : Fin n) (i : Fin k) := Prim.seq (Prim.read scope i) fun v =>
    Prim.seq (Prim.equal v j) fun e => Prim.branch e (fun _ => Prim.read q.coeff i) (fun _ => Prim.ret 0)
  have one (j i) : (cell j i).1 = if scope.get i = j then q.coeff.get i else 0 := by
    change (Prim.branch (Prim.equal (scope.get i) j).1 _ _).1 = _
    by_cases h : scope.get i = j
    · rw [(Prim.equal_spec ..).mpr h, ite_eq_left h]; rfl
    · rw [Bool.eq_false_iff.mpr (fun e => h ((Prim.equal_spec ..).mp e)), ite_eq_right h]; rfl
  have coeff (j : Fin n) : (scatterStored F scope q).1.coeff.get j = (scatter scope.get q).coeff.get j := by
    let len := (Prim.length scope).1
    let gen (v : Fin n) := sumPrefix F (cell v) len.val (Nat.le_of_eq len.property)
    refine (Prim.tabulate_get gen j).trans ?_
    have full (z : {k' : Nat // k' = k}) : (sumPrefix F (cell j) z.val (Nat.le_of_eq z.property)).1 =
        ∑ i : Fin k, if scope.get i = j then q.coeff.get i else 0 := by
      obtain ⟨_,rfl⟩ := z
      exact (sumPrefix_value ok (cell j) _ _).trans (Finset.sum_congr rfl (fun i _ => one j i))
    exact (full len).trans (Stored.get_ofFn (fun v => ∑ i, if scope.get i = v then q.coeff.get i else 0) j).symm
  have h := Vector.ext (fun i hi => coeff ⟨i,hi⟩)
  exact congrArg (fun v => (⟨v,q.rhs⟩ : Gaussian.Row (Scalar p) n)) h

theorem scatterStored_cost (F : FieldBook p) (scope : Vector (Fin n) k) (q : Gaussian.Row (Scalar p) k) :
    (scatterStored F scope q).2 ≤ 4+n*(1+k*10+5) := by
  let cell (j : Fin n) (i : Fin k) := Prim.seq (Prim.read scope i) fun v =>
    Prim.seq (Prim.equal v j) fun e => Prim.branch e (fun _ => Prim.read q.coeff i) (fun _ => Prim.ret 0)
  have c (j i) : (cell j i).2 ≤ 4 := by
    change 1+(1+(Prim.branch (Prim.equal (scope.get i) j).1 _ _).steps) ≤ _
    cases (Prim.equal (scope.get i) j).1 <;> first | exact Nat.le_refl 4 | exact Nat.le_succ 3
  let len := (Prim.length scope).1
  let gen (v : Fin n) := sumPrefix F (cell v) len.val (Nat.le_of_eq len.property)
  have gb (j) : (gen j).2 ≤ 1+k*10 :=
    (sumPrefix_cost F (cell j) _ _ 4 (c j)).trans_eq (congrArg (fun z => 1+z*10) len.property)
  have h := Prim.tabulate_cost gen _ gb
  change 1+((Prim.tabulate n gen).steps+(1+0)) ≤ _
  omega

def Equations.row (E : Equations symbols p) (F : FieldBook p) (r : PolyExplicit.Row symbols n) :
    Prim (Gaussian.Row (Scalar p) n) := do
  let _ ← Prim.tag
  match r with
  | .rel i scope =>
    let q ← E.fetch i
    scatterStored F scope q
  | .eq x y =>
    let empty ← Prim.emptyVec (Fin n)
    let a ← Prim.load x
    let b ← Prim.load y
    let v ← Prim.push empty a
    let w ← Prim.push v b
    scatterStored F w E.equality

theorem Equations.row_spec [_root_.Fact (p+1).Prime] (E : Equations symbols p) {F : FieldBook p}
    {T : Template S (Scalar p)} (ok : F.Exact) (eqs : E.Exact T) (r : PolyExplicit.Row symbols n)
    (s : Tuple (Scalar p) n) :
    (E.row F r).1.dot s = (E.row F r).1.rhs ↔ r.atom.eval T s := by
  cases r with
  | rel i scope =>
    change (scatterStored F scope (E.fetch i).1).1.dot s = (scatterStored F scope (E.fetch i).1).1.rhs ↔ _
    rw [scatterStored_value ok, scatter_dot]
    exact eqs.1 i _
  | eq x y =>
    let w := (#v[].push x).push y
    change (scatterStored F w E.equality).1.dot s = (scatterStored F w E.equality).1.rhs ↔ _
    rw [scatterStored_value ok, scatter_dot]
    exact eqs.2 _

def width (S : Signature) := max 2 (Finset.univ.sup S.ar)

theorem Equations.row_cost (E : Equations symbols p) (F : FieldBook p) (r : PolyExplicit.Row symbols n) :
    (E.row F r).2 ≤ 10+n*(1+width S*10+5) := by
  cases r with
  | rel i scope =>
    have cost := scatterStored_cost F scope (E.fetch i).1
    have ar : S.ar (symbols i) ≤ width S := (Finset.le_sup (Finset.mem_univ _)).trans (le_max_right ..)
    have bound : 4+n*(1+S.ar (symbols i)*10+5) ≤ 4+n*(1+width S*10+5) := by gcongr
    change 1+(2+(scatterStored F scope (E.fetch i).1).steps) ≤ _
    omega
  | eq x y =>
    let w := (#v[].push x).push y
    have cost := scatterStored_cost F w E.equality
    have ar : 2 ≤ width S := le_max_left ..
    have bound : 4+n*(1+2*10+5) ≤ 4+n*(1+width S*10+5) := by gcongr
    change 1+(1+(1+(1+(1+(1+(scatterStored F w E.equality).steps))))) ≤ _
    omega

def collect (f : Fin n → Prim α) : (k : Nat) → k ≤ n → Prim (List α) :=
  Prim.down (ctx := fun k => k ≤ n) (out := fun _ => List α) (fun _ => Prim.ret [])
    (fun i h prev => do
      let xs ← prev (Nat.le_of_succ_le h)
      let x ← Prim.call fun _ => f ⟨i,h⟩
      Prim.cons x xs)

theorem collect_length (f : Fin n → Prim α) (k) (h : k ≤ n) : (collect f k h).1.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih _)

theorem collect_members (f : Fin n → Prim α) (k) (h : k ≤ n) (x : α) :
    x ∈ (collect f k h).1 ↔ ∃ i : Fin n, i.val < k ∧ (f i).1 = x := by
  induction k with
  | zero => simp [collect, Prim.down, Prim.ret]
  | succ k ih =>
    change x ∈ (f ⟨k,h⟩).1 :: (collect f k _).1 ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (e | ⟨i,hi,e⟩)
      · exact ⟨⟨k,h⟩, Nat.lt_succ_self k,e.symm⟩
      · exact ⟨i, by omega, e⟩
    · rintro ⟨i,hi,e⟩
      by_cases eqn : i.val = k
      · exact Or.inl (e.symm.trans (congrArg (fun j => (f j).1) (Fin.ext eqn)))
      · exact Or.inr ⟨_,by omega,e⟩

theorem collect_cost (f : Fin n → Prim α) (k) (h : k ≤ n) (B : Nat) (hb : ∀ i, (f i).2 ≤ B) :
    (collect f k h).2 ≤ 1+k*(B+5) := by
  induction k with
  | zero => simp [collect, Prim.down, Prim.ret]
  | succ k ih =>
    have pre := ih (Nat.le_of_succ_le h)
    have cur := hb ⟨k,h⟩
    change 1+(1+((1+(collect f k _).steps)+((1+(f ⟨k,h⟩).steps)+1))) ≤ _
    rw [Nat.succ_mul]; omega

def Equations.run (E : Equations symbols p) (F : FieldBook p) (xs : Vector (PolyExplicit.Row symbols n) m) :
    Prim Bool := do
  let len ← Prim.length xs
  let rs ← collect (fun i => Prim.seq (Prim.read xs i) (E.row F)) len.val (Nat.le_of_eq len.property)
  let sol ← solve F n rs
  let _ ← Prim.tag
  return sol.isSome

theorem Equations.run_spec [_root_.Fact (p+1).Prime] (E : Equations symbols p) {F : FieldBook p}
    {T : Template S (Scalar p)} (ok : F.Exact) (eqs : E.Exact T) (xs : Vector (PolyExplicit.Row symbols n) m) :
    (E.run F xs).1 = true ↔ Solvable T (instanceOf xs) := by
  let f (i : Fin m) := Prim.seq (Prim.read xs i) (E.row F)
  let rs := (collect f xs.toArray.size (Nat.le_of_eq xs.size_toArray)).1
  change (solve F n rs).1.isSome = true ↔ _
  have sv := solve_value ok n rs
  have decision : (solve F n rs).1.isSome = (Gaussian.solve n rs).isSome := by
    rw [← sv]; cases (solve F n rs).1 <;> rfl
  rw [decision, Gaussian.solve_isSome_iff]
  apply exists_congr
  intro s
  constructor
  · intro h i
    apply (E.row_spec ok eqs (xs.get i) s).mp
    exact h _ ((collect_members f _ _ _).mpr ⟨i, xs.size_toArray.symm ▸ i.isLt, rfl⟩)
  · intro h q hq
    obtain ⟨i, _, rfl⟩ := (collect_members f _ _ _).mp hq
    exact (E.row_spec ok eqs (xs.get i) s).mpr (h i)

theorem Equations.run_cost (E : Equations symbols p) (F : FieldBook p) (xs : Vector (PolyExplicit.Row symbols n) m) :
    (E.run F xs).2 ≤ (80+width S*10)*(n+m+1)^3 := by
  let f (i : Fin m) := Prim.seq (Prim.read xs i) (E.row F)
  let rs := collect f xs.toArray.size (Nat.le_of_eq xs.size_toArray)
  have cnt : rs.1.length = m := (collect_length f _ _).trans xs.size_toArray
  have cost := solve_cost F n rs.1
  rw [cnt] at cost
  have prep := collect_cost f xs.toArray.size (Nat.le_of_eq xs.size_toArray)
    (1+(10+n*(1+width S*10+5))) (fun i => Nat.add_le_add_left (E.row_cost F (xs.get i)) 1)
  change rs.steps ≤ _ at prep
  conv at prep => rhs; rw [xs.size_toArray]
  change 1+(rs.steps+((solve F n rs.1).steps+(1+0))) ≤ _
  ring_nf at prep cost ⊢
  omega

end ZhukCSP.StoredGaussian
