import ZhukCSP.PrimCycle

namespace ZhukCSP.Stored

/-- The maximum arity and number of listed tuples remain fixed throughout
this single cycle-closure invocation. -/
def Bounded (qs : Vector (Constraint n d) m) (k r : Nat) : Prop :=
  ∀ i, (qs.get i).arity ≤ k ∧ (qs.get i).tuples.length ≤ r

theorem seed_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (bounds : Bounded qs k r) :
    (seed qs D).2 ≤ boardBound n d (boardBound n d (12 + m*(checkBound k r+6))) := by
  apply tabPairs_cost
  intro x y
  let f (q : Constraint n d) := q.checkPair D x y
  have row (i : Fin m) : (f (qs.get i)).2 ≤ checkBound k r := by
    apply ((qs.get i).checkPair_cost D x y).trans
    obtain ⟨hk,hr⟩ := bounds i
    unfold checkBound supportBound validBound
    gcongr
  let check (i : Fin m) := Prim.seq (Prim.read qs i) f
  have h := Prim.allBelow_cost check m (Nat.le_refl _) (1+checkBound k r)
    (fun i => Nat.add_le_add_left (row i) 1)
  have hv : (Prim.allVec qs f).2 ≤ 2+m*(checkBound k r+6) := by
    change 1+(Prim.allBelow check qs.toArray.size _).steps ≤ _
    simp only [qs.size_toArray]
    rw [show 1+checkBound k r+5 = checkBound k r+6 by omega] at h
    omega
  let eqs := Prim.whenTrue (Prim.equal x.1 y.1) (fun _ => Prim.equal x.2 y.2)
  have eqc : eqs.steps ≤ 3 := Prim.whenTrue_cost .. 
  let c := Prim.both eqs (fun _ => Prim.allVec qs f)
  let b := Prim.both (atCell D y) (fun _ => c)
  have hc : c.steps ≤ eqs.steps+1+(Prim.allVec qs f).steps := Prim.both_cost ..
  have hb : b.steps ≤ 3+c.steps := Prim.both_cost ..
  have ha : (seedTest qs D x y).steps ≤ 3+b.steps := Prim.both_cost ..
  omega

def passBound (n m d k r : Nat) :=
  boardBound n d (boardBound n d (12+m*(checkBound k r+6))) +
    (3+(n*d)*(n*d)*(tightenBound n d+4) + boardBound n d 7)

theorem pass_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (bounds : Bounded qs k r) :
    (pass qs D).2 ≤ passBound n m d k r := by
  let R := (seed qs D).1
  let C := (closePairs R).1
  have diag : (diagonal D C).2 ≤ boardBound n d 7 := board_cost _ _ (fun _ => Prim.both_cost ..)
  exact Nat.add_le_add (seed_cost _ _ bounds) (Nat.add_le_add (closePairs_cost R) diag)

def cycleBound (n m d k r : Nat) := 2+n*d*(passBound n m d k r+4)

theorem cycle_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (bounds : Bounded qs k r) :
    (cycle qs D).2 ≤ cycleBound n m d k r := by
  have h := Prim.iterate_cost (pass qs) (n*d) D _ (fun X => pass_cost qs X bounds)
  change 1+(Prim.iterate (pass qs) (n*d) D).steps ≤ 2+_
  omega

/-- Polynomial upper bounds in the two variable input dimensions. -/
def PolyBound (f : Nat → Nat → Nat) : Prop :=
  ∃ C E : Nat, ∀ n m, f n m ≤ C*(n+m+1)^E

theorem bound_const (c : Nat) : PolyBound (fun _ _ => c) :=
  ⟨c,0,fun _ _ => by simp⟩

theorem bound_vars : PolyBound (fun n _ => n) :=
  ⟨1,1,fun n m => by simp; omega⟩

theorem bound_rows : PolyBound (fun _ m => m) :=
  ⟨1,1,fun n m => by simp; omega⟩

theorem bound_add {f g} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n m => f n m+g n m) := by
  obtain ⟨a,i,hi⟩ := hf
  obtain ⟨b,j,hj⟩ := hg
  refine ⟨a+b,max i j,fun n m => ?_⟩
  rw [Nat.add_mul]
  have hp : 1 ≤ n+m+1 := by omega
  exact Nat.add_le_add ((hi n m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_left i j))))
    ((hj n m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_right i j))))

theorem bound_mul {f g} (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun n m => f n m*g n m) := by
  obtain ⟨a,i,hi⟩ := hf
  obtain ⟨b,j,hj⟩ := hg
  refine ⟨a*b,i+j,fun n m => (Nat.mul_le_mul (hi n m) (hj n m)).trans_eq ?_⟩
  rw [pow_add]; ring

theorem fixed_cycle_polynomial (d k r : Nat) : PolyBound (fun n m => cycleBound n m d k r) := by
  unfold cycleBound passBound boardBound tightenBound
  repeat' first | exact bound_const _ | exact bound_vars | exact bound_rows | apply bound_add | apply bound_mul

open PolyExplicit
variable {S : Signature} {symbols : Fin t ≃ S.Sym}

/-- The equality diagonal is a fixed list just like each relation table. -/
structure Decoder (symbols : Fin t ≃ S.Sym) (d : Nat) where
  relations : Book symbols d
  equality : List (Vector (Fin d) 2)

def Decoder.ofBook (B : Book symbols d) : Decoder symbols d :=
  ⟨B, List.ofFn (fun i : Fin d => #v[i,i])⟩

def storedConstraint (v : Vector (Fin n) k) (ts : List (Vector (Fin d) k)) : Prim (Constraint n d) :=
  Prim.seq (Prim.length v) fun size =>
    Prim.ret ⟨size.val, v.cast size.property.symm, cast (congrArg (fun j => List (Vector (Fin d) j)) size.property.symm) ts⟩

theorem storedConstraint_value (v : Vector (Fin n) k) (ts : List (Vector (Fin d) k)) :
    (storedConstraint v ts).1 = ⟨k,v,ts⟩ := by
  have val (len : {j : Nat // j = k}) :
      (⟨len.val, v.cast len.property.symm, cast (congrArg (fun j => List (Vector (Fin d) j)) len.property.symm) ts⟩ :
        Constraint n d) = ⟨k,v,ts⟩ := by rcases len with ⟨_,rfl⟩; rfl
  exact val (Prim.length v).1

def Decoder.decode (B : Decoder symbols d) (row : Row symbols n) : Prim (Constraint n d) := do
  let _ ← Prim.tag
  match row with
  | .rel i scope =>
    Prim.seqEq (Prim.load i) fun j e => do
      let ts ← B.relations.fetch j
      storedConstraint scope (cast (congrArg (fun z => List (Vector (Fin d) (S.ar (symbols z)))) (show j = i from e)) ts)
  | .eq x y =>
    let empty ← Prim.emptyVec (Fin n)
    let a ← Prim.load x
    let b ← Prim.load y
    let first ← Prim.push empty a
    let v ← Prim.push first b
    storedConstraint v B.equality

def Decoder.compile (B : Decoder symbols d) (rows : Vector (Row symbols n) m) :=
  Prim.seq (Prim.length rows) fun len =>
    Prim.seq (Prim.tabulate len.val (fun i => Prim.seq (Prim.read rows (Fin.cast len.property i)) B.decode))
      fun out => Prim.ret (out.cast len.property)

theorem Decoder.decode_cost (B : Decoder symbols d) (r : Row symbols n) : (B.decode r).2 ≤ 7 := by
  cases r with
  | eq => exact Nat.le_refl 7
  | rel => change 5 ≤ 7; decide

theorem Decoder.compile_cost (B : Decoder symbols d) (rows : Vector (Row symbols n) m) :
    (B.compile rows).2 ≤ 3+m*13 := by
  let len := (Prim.length rows).1
  let f (i : Fin len.val) := Prim.seq (Prim.read rows (Fin.cast len.property i)) B.decode
  have h := Prim.tabulate_cost f 8 (fun i => Nat.add_le_add_left (B.decode_cost _) 1)
  change 1+((Prim.tabulate len.val f).steps+0) ≤ _
  conv at h => rhs; rw [len.property]
  omega

theorem Decoder.compile_get (B : Decoder symbols d) (rows : Vector (Row symbols n) m) (i : Fin m) :
    (B.compile rows).1.get i = (B.decode (rows.get i)).1 := by
  let len := (Prim.length rows).1
  let f (i : Fin len.val) := Prim.seq (Prim.read rows (Fin.cast len.property i)) B.decode
  exact Prim.tabulate_get f (Fin.cast len.property.symm i)

private theorem stored_satisfied (v : Vector (Fin n) k) (ts : List (Vector (Fin d) k)) (s : Fin n → Fin d) :
    (⟨k,v,ts⟩ : Constraint n d).table.Satisfied s ↔ ∃ w ∈ ts, w.get = s ∘ v.get :=
  List.mem_toFinset.trans List.mem_map

theorem Decoder.decode_spec (B : Book symbols d) {T : Template S (Fin d)} (ok : B.Exact T)
    (r : Row symbols n) (s : Fin n → Fin d) :
    ((Decoder.ofBook B).decode r).1.table.Satisfied s ↔ r.atom.eval T s := by
  cases r with
  | rel i scope =>
    change (storedConstraint scope (B.fetch i).1).1.table.Satisfied s ↔ _
    rw [storedConstraint_value, stored_satisfied]
    exact ok i _
  | eq x y =>
    let v := (#v[].push x).push y
    change (storedConstraint v (List.ofFn (fun i : Fin d => #v[i,i]))).1.table.Satisfied s ↔ s x = s y
    rw [storedConstraint_value, stored_satisfied]
    simp only [List.mem_ofFn]
    constructor
    · rintro ⟨_,⟨i,rfl⟩,e⟩
      exact (congrFun e (0 : Fin 2)).symm.trans (congrFun e (1 : Fin 2))
    · intro h
      refine ⟨#v[s x,s x],⟨s x,rfl⟩,funext (fun j => ?_)⟩
      fin_cases j
      · rfl
      · exact h

def Decoder.maxArity (_B : Decoder symbols d) := max 2 (Finset.univ.sup S.ar)
def Decoder.maxTuples (B : Decoder symbols d) :=
  max B.equality.length (Finset.univ.sup (fun i => (B.relations.fetch i).1.length))

theorem Decoder.compiled_bounded (B : Decoder symbols d) (xs : Vector (Row symbols n) m) :
    Bounded (B.compile xs).1 B.maxArity B.maxTuples := by
  intro i
  rw [Decoder.compile_get]
  cases xs.get i with
  | eq x y =>
    change (storedConstraint ((#v[].push x).push y) B.equality).1.arity ≤ _ ∧
      (storedConstraint ((#v[].push x).push y) B.equality).1.tuples.length ≤ _
    rw [storedConstraint_value]
    exact ⟨le_max_left ..,le_max_left ..⟩
  | rel i scope =>
    change (storedConstraint scope (B.relations.fetch i).1).1.arity ≤ _ ∧
      (storedConstraint scope (B.relations.fetch i).1).1.tuples.length ≤ _
    rw [storedConstraint_value]
    exact ⟨(Finset.le_sup (f := S.ar) (Finset.mem_univ _)).trans (le_max_right ..),
      (Finset.le_sup (f := fun i => (B.relations.fetch i).1.length) (Finset.mem_univ i)).trans (le_max_right ..)⟩

/-- Decode the instance, create its full domain matrix, and close it under
binary consistency and diagonal pruning. -/
def Decoder.prune (B : Decoder symbols d) (xs : Vector (Row symbols n) m) := do
  let qs ← B.compile xs
  let D ← board n d (fun _ => Prim.ret true)
  cycle qs D

theorem Decoder.prune_cost (B : Decoder symbols d) :
    ∃ C E : Nat, ∀ {n m} (xs : Vector (Row symbols n) m),
      (B.prune xs).2 ≤ C*(n+m+1)^E := by
  have bound : PolyBound (fun n m => 3+m*13 + (boardBound n d 0 + cycleBound n m d B.maxArity B.maxTuples)) := by
    apply bound_add
    · apply bound_add (bound_const 3) (bound_mul bound_rows (bound_const 13))
    · apply bound_add _ (fixed_cycle_polynomial ..)
      unfold boardBound
      repeat' first | exact bound_const _ | exact bound_vars | apply bound_add | apply bound_mul
  obtain ⟨c,e,h⟩ := bound
  exact ⟨c,e,fun xs => (Nat.add_le_add (B.compile_cost xs) (Nat.add_le_add
    (board_cost (fun _ => Prim.ret true) 0 (fun _ => Nat.zero_le _))
    (cycle_cost _ _ (B.compiled_bounded xs)))).trans (h _ _)⟩

theorem Decoder.prune_solution (B : Book symbols d) {T : Template S (Fin d)} (ok : B.Exact T)
    (xs : Vector (Row symbols n) m) (s : Fin n → Fin d) :
    (InDomain s (domainSet ((Decoder.ofBook B).prune xs).1) ∧ Solution T (instanceOf xs) s) ↔
    Solution T (instanceOf xs) s := by
  refine ⟨And.right,fun sol => ⟨?_,sol⟩⟩
  let qs := ((Decoder.ofBook B).compile xs).1
  let D := (board n d (fun _ => Prim.ret true)).1
  change InDomain s (domainSet (cycle qs D).1)
  rw [cycle_spec]
  apply ((cyclePrune_solution_iff (fun i => (qs.get i).table) (domainSet D) s).mpr
    (show NetworkSolution (fun i => (qs.get i).table) (domainSet D) s from ⟨?_,?_⟩)).1
  · intro v
    exact (domain_mem ..).mpr (at_board _ _)
  · intro i
    change (((Decoder.ofBook B).compile xs).1.get i).table.Satisfied s
    rw [Decoder.compile_get]
    exact (Decoder.decode_spec B ok _ s).mpr (sol i)

end ZhukCSP.Stored
