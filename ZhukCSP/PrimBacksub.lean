import ZhukCSP.PrimGaussian
import ZhukCSP.PolyLearnEquation

namespace ZhukCSP.StoredGaussian
open Gaussian Prim

/-- Accumulate a dot product (or another sum of read cells) in a field register. -/
def sumPrefix (F : FieldBook p) (f : Fin n → Prim (Fin (p+1))) :
    (k : Nat) → k ≤ n → Prim (Fin (p+1)) :=
  Prim.down (ctx := fun k => k ≤ n) (out := fun _ => Fin (p+1)) (fun _ => Prim.ret 0)
    (fun k h prev => do
      let a ← prev (Nat.le_of_succ_le h)
      let b ← Prim.call fun _ => f ⟨k,h⟩
      lookup F.plus a b)

theorem sumPrefix_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (f : Fin n → Prim (Scalar p)) (k : Nat) (h : k ≤ n) :
    (sumPrefix F f k h).1 = ∑ i : Fin k, (f ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩).1 := by
  induction k with
  | zero => simp [sumPrefix, Prim.down, Prim.ret]; rfl
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ok.1 _ _).trans (congrArg₂ (·+·) (ih _) rfl)

theorem sumPrefix_cost (F : FieldBook p) (f : Fin n → Prim (Fin (p+1))) (k) (h : k ≤ n) (B)
    (hb : ∀ i, (f i).2 ≤ B) : (sumPrefix F f k h).2 ≤ 1+k*(B+6) := by
  induction k with
  | zero => simp [sumPrefix, Prim.down, Prim.ret]
  | succ k ih =>
    have pre := ih (Nat.le_of_succ_le h)
    have cell := hb ⟨k,h⟩
    change 1+(1+((1+(sumPrefix F f k _).steps)+((1+(f ⟨k,h⟩).steps)+2))) ≤ _
    rw [Nat.succ_mul]; omega

def dotTail (F : FieldBook p) (r : Row (Scalar p) (n+1)) (x : Vector (Fin (p+1)) n) :=
  sumPrefix F (fun i => do
    let a ← tailEntry r i
    let b ← Prim.read x i
    lookup F.times a b) n (Nat.le_refl n)

theorem dotTail_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (r : Row (Scalar p) (n+1)) (x : Vector (Fin (p+1)) n) :
    (dotTail F r x).1 = r.tail.dot x.get := by
  erw [dotTail, sumPrefix_value ok]
  apply Finset.sum_congr rfl
  intro i _
  exact (ok.2.2.1 _ _).trans (congrArg (· * (x.get i : Scalar p))
    (get_fn_tail i).symm)
where
  get_fn_tail (i : Fin n) : r.tail.coeff.get i = r.coeff.get i.succ := by
    change (Vector.ofFn _)[i.val] = _
    simp

theorem dotTail_cost (F : FieldBook p) (r : Row (Scalar p) (n+1)) (x : Vector (Fin (p+1)) n) :
    (dotTail F r x).2 ≤ 1+n*11 := sumPrefix_cost _ _ _ _ 5 (fun _ => Nat.le_refl 5)

def prepend (a : α) (xs : Vector α n) : Prim (Vector α (n+1)) := do
  let empty ← Prim.emptyVec α
  let head ← Prim.push empty a
  let ys ← Prim.extend head (Prim.read xs) n (Nat.le_refl n)
  return ys.cast (Nat.add_comm 1 n)

theorem prepend_get (a : α) (xs : Vector α n) :
    (prepend a xs).1.get = Fin.cons a xs.get := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Prim.extend_left (#v[].push a) (Prim.read xs) _ (Nat.le_refl n) (0 : Fin 1)
  · have h := Prim.extend_right (#v[].push a) (Prim.read xs) _ (Nat.le_refl n) j j.isLt
    rw [Fin.cons_succ]
    change (Prim.extend (#v[].push a) (Prim.read xs) n _).1[j.val+1]' (by omega) = xs.get j
    have pos : (j.val+1 : Nat) = 1+j.val := Nat.add_comm ..
    exact (congrArg (Prim.extend (#v[].push a) (Prim.read xs) n (Nat.le_refl n)).1.get
      (show (⟨j.val+1, by omega⟩ : Fin (1+n)) = ⟨1+j.val, by omega⟩ from Fin.ext pos)).trans h

theorem prepend_cost (a : α) (xs : Vector α n) : (prepend a xs).2 ≤ 3+n*6 := by
  have h := Prim.extend_cost (#v[].push a) (Prim.read xs) n (Nat.le_refl n) 1 (fun _ => Nat.le_refl 1)
  change 1+(1+((Prim.extend (#v[].push a) (Prim.read xs) n _).steps+0)) ≤ _
  omega

def recover (F : FieldBook p) (q : Option (Row (Scalar p) (n+1))) (x : Vector (Fin (p+1)) n) :
    Prim (Vector (Fin (p+1)) (n+1)) := do
  let _ ← Prim.tag
  match q with
  | none => prepend 0 x
  | some r =>
    let dot ← dotTail F r x
    let rhs ← Prim.load r.rhs
    let diff ← lookup F.minus rhs dot
    let head ← Prim.read r.coeff 0
    let a ← lookup F.quotient diff head
    prepend a x

theorem recover_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (q : Option (Row (Scalar p) (n+1))) (x : Vector (Fin (p+1)) n) :
    (recover F q x).1.get = Gaussian.extend q x.get := by
  cases q with
  | none => exact prepend_get _ _
  | some r =>
    refine (prepend_get _ _).trans ?_
    apply congrArg (fun a : Scalar p => Fin.cons (α := fun _ : Fin (n+1) => Scalar p) a x.get)
    change (lookup F.quotient (lookup F.minus r.rhs (dotTail F r x).1).1 r.head).1 = _
    erw [ok.2.2.2, ok.2.1, dotTail_value ok]

theorem recover_cost (F : FieldBook p) (q : Option (Row (Scalar p) (n+1))) (x : Vector (Fin (p+1)) n) :
    (recover F q x).2 ≤ 11+n*17 := by
  cases q with
  | none =>
    have h := prepend_cost (0 : Fin (p+1)) x
    change 1+(prepend 0 x).steps ≤ _; omega
  | some r =>
    let a := (lookup F.quotient (lookup F.minus r.rhs (dotTail F r x).1).1 (r.coeff.get 0)).1
    have dh := dotTail_cost F r x
    have h := prepend_cost a x
    change 1+((dotTail F r x).steps+(1+(2+(1+(2+(prepend a x).steps))))) ≤ _
    omega

def nonzero (r : Row (Scalar p) 0) : Prim Bool := do
  let rhs ← Prim.load r.rhs
  let z ← Prim.equal rhs 0
  Prim.negate z

def base (rs : List (Row (Scalar p) 0)) : Prim (Option (Vector (Fin (p+1)) 0)) := do
  let bad ← Prim.anyList nonzero rs
  Prim.branch bad (fun _ => Prim.ret none) (fun _ => Prim.seq (Prim.emptyVec _) (fun v => Prim.ret (some v)))

def finish (F : FieldBook p) (q : Option (Row (Scalar p) (n+1))) (rest : Option (Vector (Scalar p) n)) :
    Prim (Option (Vector (Scalar p) (n+1))) := do
  let _ ← Prim.tag
  match rest with
  | none => return none
  | some x => Prim.seq (recover F q x) (fun v => Prim.ret (some v))

def solve (F : FieldBook p) :
    (n : Nat) → List (Row (Scalar p) n) → Prim (Option (Vector (Scalar p) n)) :=
  Prim.down (ctx := fun n => List (Row (Scalar p) n)) base
    (fun _ rs prev => do
      let q ← findPivot rs
      let next ← lower F q rs
      let rest ← prev next
      finish F q rest)

theorem solve_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (n : Nat) (rs : List (Row (Scalar p) n)) :
    ((solve F n rs).1.map Vector.get) = Gaussian.solve n rs := by
  induction n with
  | zero =>
    have bad : (Prim.anyList nonzero rs).1 = true ↔ ∃ r ∈ rs, r.rhs ≠ 0 := by
      rw [Prim.anyList_spec]
      apply exists_congr; intro r; apply and_congr_right'; change (! (Prim.equal r.rhs 0).1) = true ↔ _
      rw [Bool.not_eq_true', ← Bool.not_eq_true]
      exact not_congr (Prim.equal_spec _ _)
    have yes : rs.all (fun r => decide (r.rhs = 0)) = true ↔ ¬ ∃ r ∈ rs, r.rhs ≠ 0 := by simp
    change Option.map Vector.get (Prim.branch (Prim.anyList nonzero rs).1
      (fun _ => Prim.ret (none : Option (Vector (Scalar p) 0)))
      (fun _ => Prim.seq (Prim.emptyVec _) (fun v => Prim.ret (some v)))).result = _
    rw [Gaussian.solve]
    cases h : (Prim.anyList nonzero rs).1 with
    | true => rw [ite_eq_right (fun z => yes.mp z (bad.mp h))]; rfl
    | false =>
      rw [ite_eq_left (yes.mpr (fun z => Bool.noConfusion (h.symm.trans (bad.mpr z))))]
      exact congrArg some (funext (fun i => Fin.elim0 i))
  | succ n ih =>
    let q := (findPivot rs).1
    let next := (lower F q rs).1
    let rest := (solve F n next).1
    have pv : q = pivot rs := findPivot_value rs
    have low : next = descend (pivot rs) rs := (lower_value ok q rs).trans (congrArg (fun j => descend j rs) pv)
    have recurs : rest.map Vector.get = Gaussian.solve n (descend (pivot rs) rs) := (ih next).trans (congrArg _ low)
    change (finish F q rest).1.map Vector.get = _
    rw [Gaussian.solve, ← recurs]
    cases rest with
    | none => rfl
    | some x => exact congrArg some ((recover_value ok q x).trans (congrArg (fun j : Option (Row (Scalar p) (n+1)) => Gaussian.extend j x.get) pv))

theorem solve_cost (F : FieldBook p) (n : Nat) (rs : List (Row (Scalar p) n)) :
    (solve F n rs).2 ≤ 50*(rs.length+1)*(n+1)^2 := by
  induction n with
  | zero =>
    have scan := Prim.anyList_cost (@nonzero p) rs 3 (fun _ => Nat.le_refl 3)
    change 1+((Prim.anyList nonzero rs).steps + (Prim.branch (Prim.anyList nonzero rs).1 _ _).steps) ≤ _
    cases (Prim.anyList nonzero rs).1 <;> simp only [Prim.branch, Prim.ret, Prim.seq, Prim.emptyVec] <;> omega
  | succ n ih =>
    let q := (findPivot rs).1
    let next := (lower F q rs).1
    let rest := (solve F n next).1
    have same : next.length = rs.length := by
      change (lower F q rs).1.length = _
      cases q with
      | none => exact (congrArg List.length (Prim.mapList_result tailRow rs)).trans (List.length_map ..)
      | some r => exact (congrArg List.length (Prim.mapList_result (reduceRow F r) rs)).trans (List.length_map ..)
    have rc := ih next
    rw [same] at rc
    have fc := findPivot_cost rs
    have lc := lower_cost F q rs
    have back (r : Option (Vector (Scalar p) n)) : (finish F q r).2 ≤ 12+n*17 := by
      cases r with
      | none => change 1 ≤ _; omega
      | some x =>
        have bh := recover_cost F q x
        change 1+((recover F q x).steps+0) ≤ _; omega
    have h := back rest
    change 1+(1+((findPivot rs).steps+((lower F q rs).steps+((1+(solve F n next).steps)+(finish F q rest).steps)))) ≤ _
    nlinarith only [rc,fc,lc,h,Nat.zero_le rs.length,Nat.zero_le n,Nat.zero_le (rs.length*n)]

/-- Build each query vector in fresh storage. No shared vector is copied by an opaque update. -/
def axisPoint (F : FieldBook p) (t : Vector (Scalar p) n) (i : Fin n) (a : Scalar p) := do
  let x ← Prim.read t i
  let y ← lookup F.plus x a
  Prim.tabulate n fun j => Prim.seq (Prim.equal i j) fun same =>
    Prim.branch same (fun _ => Prim.ret y) (fun _ => Prim.read t j)

theorem axisPoint_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact) (t : Vector (Scalar p) n)
    (i : Fin n) (a : Scalar p) : (axisPoint F t i a).1.get = t.get + a • Pi.single i 1 := by
  funext j
  change (Prim.tabulate n _).1.get j = _
  rw [Prim.tabulate_get]
  change (Prim.branch (Prim.equal i j).1 _ _).1 = _
  by_cases e : i = j
  · subst j
    rw [(Prim.equal_spec i i).mpr rfl]
    exact (ok.1 (t.get i) a).trans (show t.get i + a = t.get i + a * (Pi.single i 1 : Fin n → Scalar p) i by simp)
  · rw [Bool.eq_false_iff.mpr (fun h => e ((Prim.equal_spec ..).mp h))]
    exact (show t.get j = t.get j + a * (Pi.single i 1 : Fin n → Scalar p) j by simp [Pi.single_eq_of_ne (Ne.symm e)])

theorem axisPoint_cost (F : FieldBook p) (t : Vector (Scalar p) n) (i : Fin n) (a : Scalar p) :
    (axisPoint F t i a).2 ≤ 3+(2+n*8) := by
  change 1+(2+(Prim.tabulate n _).steps) ≤ _
  rw [← Nat.add_assoc]
  apply Nat.add_le_add_left
  apply Prim.tabulate_cost
  intro j
  change 1+(Prim.branch (Prim.equal i j).1 _ _).steps ≤ 3
  cases (Prim.equal i j).1 with
  | true => exact Nat.le_succ 2
  | false => exact Nat.le_refl 3

def axisTrial (F : FieldBook p) (test : Vector (Scalar p) n → Prim Bool) (t : Vector (Scalar p) n)
    (i : Fin n) (a : Scalar p) : Prim (Scalar p) := do
  let v ← axisPoint F t i a
  let yes ← Prim.call fun _ => test v
  Prim.branch yes (fun _ => lookup F.quotient 1 a) (fun _ => Prim.ret (0 : Fin (p+1)))

def recoverRow (F : FieldBook p) (test : Vector (Scalar p) n → Prim Bool) (t : Vector (Scalar p) n) :
    Prim (Row (Scalar p) n) := do
  let c ← Prim.tabulate n fun i => sumPrefix F (axisTrial F test t i) (p+1) (Nat.le_refl _)
  let value ← sumPrefix F (fun j => do
    let a ← Prim.read c j
    let b ← Prim.read t j
    lookup F.times a b) n (Nat.le_refl _)
  let rhs ← lookup F.plus 1 value
  return ⟨c,rhs⟩

theorem recoverRow_value [Fact (p+1).Prime] {F : FieldBook p} (ok : F.Exact)
    (test : Vector (Scalar p) n → Prim Bool) (pred : Tuple (Scalar p) n → Bool)
    (agrees : ∀ v, (test v).1 = pred v.get) (t : Vector (Scalar p) n) :
    (recoverRow F test t).1 = Gaussian.recoverEquation (p+1) pred t.get := by
  have trial (i a) : (axisTrial F test t i a).1 =
      if pred (t.get + a • Pi.single i 1) then a⁻¹ else 0 := by
    change (Prim.branch (test (axisPoint F t i a).1).1 _ _).result = _
    erw [agrees,axisPoint_value ok]
    cases pred (t.get + a • Pi.single i 1) with
    | false => rfl
    | true => exact (ok.2.2.2 _ _).trans (one_div a)
  let cf : Prim (Vector (Scalar p) n) := Prim.tabulate n fun i => sumPrefix F (axisTrial F test t i) (p+1) (Nat.le_refl _)
  have coeff : cf.1 = Vector.ofFn (axisCoefficient (p+1) pred t.get) := by
    apply Vector.ext
    intro j hj
    change cf.1.get ⟨j,hj⟩ = (Vector.ofFn _).get ⟨j,hj⟩
    erw [show cf.1.get ⟨j,hj⟩ = _ from Prim.tabulate_get _ ⟨j,hj⟩, show (Vector.ofFn (axisCoefficient (p+1) pred t.get)).get ⟨j,hj⟩ = _ from Vector.getElem_ofFn (h := hj), sumPrefix_value ok]
    apply Finset.sum_congr rfl
    intro a _
    exact trial _ a
  let f (i : Fin n) := Prim.seq (Prim.read cf.1 i) fun a => Prim.seq (Prim.read t i) (lookup F.times a)
  have dot : (sumPrefix F f n (Nat.le_refl _)).1 = (Row.mk cf.1 0).dot t.get := by
    erw [sumPrefix_value ok]
    apply Finset.sum_congr rfl
    exact fun i _ => ok.2.2.1 _ _
  change Row.mk cf.result (lookup F.plus 1 (sumPrefix F f n _).1).1 = _
  erw [ok.1,dot,coeff]; rfl

def recoveryBound (p n query : Nat) :=
  (2+n*((1+(p+1)*((3+(2+n*8)+(1+query)+3)+6))+5))+(1+n*10)+2

theorem recoverRow_cost (F : FieldBook p) (test : Vector (Scalar p) n → Prim Bool)
    (B : Nat) (hb : ∀ v, (test v).2 ≤ B) (t : Vector (Scalar p) n) :
    (recoverRow F test t).2 ≤ recoveryBound p n B := by
  let cf : Prim (Vector (Scalar p) n) := Prim.tabulate n fun i => sumPrefix F (axisTrial F test t i) (p+1) (Nat.le_refl _)
  have tr (i a) : (axisTrial F test t i a).steps ≤ 3+(2+n*8)+(1+B)+3 := by
    have xp := axisPoint_cost F t i a
    have qr := hb (axisPoint F t i a).1
    change (axisPoint F t i a).steps+((1+(test (axisPoint F t i a).1).steps)+(Prim.branch (test (axisPoint F t i a).1).result (fun _ => lookup F.quotient 1 a) (fun _ => Prim.ret 0)).steps) ≤ _
    cases (test (axisPoint F t i a).1).result <;>
      simp only [Prim.branch, lookup, Prim.seq, Prim.read, Prim.ret] <;> omega
  have cfb : cf.steps ≤ 2+n*((1+(p+1)*((3+(2+n*8)+(1+B)+3)+6))+5) :=
    Prim.tabulate_cost _ _ (fun i => sumPrefix_cost F _ _ _ _ (tr i))
  let f (i : Fin n) := Prim.seq (Prim.read cf.1 i) fun a => Prim.seq (Prim.read t i) (lookup F.times a)
  have dt := sumPrefix_cost F f n (Nat.le_refl _) 4 (fun _ => Nat.le_refl 4)
  change cf.steps+((sumPrefix F f n _).steps+(2+0)) ≤ _
  unfold recoveryBound
  omega

/-- Each block is a stored coefficient vector; the tag aligns its length and
field with the corresponding entries of the fixed layout. -/
abbrev Block (q dim : Fin k → Nat) (i : Fin k) := Vector (Scalar (q i)) (dim i)

structure ProductPoint (q dim : Fin k → Nat) where
  blocks : Vector ((i : Fin k) × Block q dim i) k
  tag : ∀ i, (blocks.get i).1 = i

variable {k : Nat} {q dim : Fin k → Nat}

def ProductPoint.block (t : ProductPoint q dim) (i : Fin k) : Prim (Block q dim i) :=
  Prim.seqEq (Prim.readOperand t.blocks i) fun e h =>
    Prim.ret (cast (congrArg (Block q dim) ((congrArg Sigma.fst h).trans (t.tag i))) e.2)

def ProductPoint.value (t : ProductPoint q dim) : PolyMixed.Space (fun i => q i+1) dim :=
  fun i => (t.block i).1.get

def ProductPoint.replace (t : ProductPoint q dim) (i : Fin k) (v : Block q dim i) : Prim (ProductPoint q dim) :=
  let slot (j : Fin k) := Prim.seq (Prim.equal i j) fun yes =>
    Prim.branch yes (fun _ => Prim.ret (Sigma.mk i v)) (fun _ => Prim.read t.blocks j)
  Prim.seqEq (Prim.tabulate k slot) fun entries he => Prim.ret ⟨entries,fun j => by
    rw [he, Prim.tabulate_get]
    change (Prim.branch (Prim.equal i j).1 (fun _ => Prim.ret (⟨i,v⟩ : Sigma (Block q dim))) (fun _ => Prim.read t.blocks j)).1.1 = j
    by_cases e : i = j
    · rw [(Prim.equal_spec ..).mpr e]; exact e
    · rw [Bool.eq_false_iff.mpr (fun h => e ((Prim.equal_spec ..).mp h))]; exact t.tag j⟩

theorem replace_value (t : ProductPoint q dim) (i : Fin k) (v : Block q dim i) :
    (t.replace i v).1.value = Function.update t.value i v.get := by
  let slots (j : Fin k) := Prim.seq (Prim.equal i j) fun yes =>
    Prim.branch yes (fun _ => Prim.ret (Sigma.mk i v)) (fun _ => Prim.read t.blocks j)
  let s := (t.replace i v).1
  have at_j (j : Fin k) : s.blocks.get j = (slots j).1 := Prim.tabulate_get .. 
  have unpack (z : ProductPoint q dim) (j : Fin k) (a : Block q dim j)
      (hit : z.blocks.get j = Sigma.mk j a) : (z.block j).1 = a := by
    have aux (e : (x : Fin k) × Block q dim x) (he : e = Sigma.mk j a) :
      cast (congrArg (Block q dim) (congrArg Sigma.fst he)) e.2 = a := by subst e; rfl
    exact aux _ hit
  have tagged (j : Fin k) : t.blocks.get j = Sigma.mk j (t.block j).1 := by
    have eta (z : Sigma (Block q dim)) (j : Fin k) (e : z.1 = j) :
        z = Sigma.mk j (cast (congrArg (Block q dim) e) z.2) := by cases e; rfl
    exact eta _ j (t.tag j)
  funext j
  by_cases eqn : i = j
  · subst j
    have hit : s.blocks.get i = Sigma.mk i v := (at_j i).trans (by
      change (Prim.branch (Prim.equal i i).1 _ _).1 = _
      rw [(Prim.equal_spec ..).mpr rfl]; rfl)
    rw [Function.update_self]
    exact congrArg Vector.get (unpack s i v hit)
  · have hit : s.blocks.get j = t.blocks.get j := (at_j j).trans (by
      change (Prim.branch (Prim.equal i j).1 _ _).1 = _
      rw [Bool.eq_false_iff.mpr (fun h => eqn ((Prim.equal_spec ..).mp h))]; rfl)
    rw [Function.update_of_ne (Ne.symm eqn)]
    exact congrArg Vector.get (unpack s j _ (hit.trans (tagged j)))

theorem replace_cost (t : ProductPoint q dim) (i : Fin k) (v : Block q dim i) :
    (t.replace i v).2 ≤ 2+k*8 := by
  change (Prim.tabulate k _).steps+0 ≤ _
  rw [Nat.add_zero]
  apply Prim.tabulate_cost
  intro j
  change 1+(Prim.branch (Prim.equal i j).1 _ _).steps ≤ 3
  cases (Prim.equal i j).1 with
  | true => exact Nat.le_succ 2
  | false => exact Nat.le_refl 3

/-- A probe changes exactly one prime block, then dispatches the counted
subproblem on its complete parameter vector. -/
def learnBlock (t : ProductPoint q dim) (i : Fin k) (F : FieldBook (q i))
    (test : ProductPoint q dim → Prim Bool) := do
  let base ← t.block i
  recoverRow F (fun v => Prim.seq (t.replace i v) fun x => Prim.call fun _ => test x) base

theorem learnBlock_value (t : ProductPoint q dim) (i : Fin k) [Fact (q i+1).Prime]
    {F : FieldBook (q i)} (ok : F.Exact) (test : ProductPoint q dim → Prim Bool)
    (pred : PolyMixed.Space (fun j => q j+1) dim → Bool) (h : ∀ x, (test x).1 = pred x.value) :
    (learnBlock t i F test).1 = PolyMixed.learn i pred t.value := by
  apply recoverRow_value ok _ (fun x => pred (Function.update t.value i x))
  intro v
  exact (h _).trans (congrArg pred (replace_value t i v))

theorem learnBlock_cost (t : ProductPoint q dim) (i : Fin k) (F : FieldBook (q i))
    (test : ProductPoint q dim → Prim Bool) (B : Nat) (h : ∀ x, (test x).2 ≤ B) :
    (learnBlock t i F test).2 ≤ 2+recoveryBound (q i) (dim i) ((2+k*8)+(1+B)) := by
  apply Nat.add_le_add_left
  apply recoverRow_cost
  intro v
  exact Nat.add_le_add (replace_cost t i v) (Nat.add_le_add_left (h _) 1)

structure ProductFields (q : Fin k → Nat) where
  books : Vector ((i : Fin k) × FieldBook (q i)) k
  tag : ∀ i, (books.get i).1 = i

def ProductFields.field (F : ProductFields q) (i : Fin k) : Prim (FieldBook (q i)) :=
  Prim.seqEq (Prim.readOperand F.books i) fun e h => Prim.ret
    (cast (congrArg (fun j => FieldBook (q j)) ((congrArg Sigma.fst h).trans (F.tag i))) e.2)

def hasPivot {p n : Nat} (v : Vector (Fin (p+1)) n) := Prim.someIndex n fun j => do
  let a ← Prim.read v j
  let zero ← Prim.equal a 0
  Prim.negate zero

theorem hasPivot_spec {p n : Nat} (v : Vector (Fin (p+1)) n) :
    (hasPivot v).1 = true ↔ ∃ j, v.get j ≠ 0 := by
  rw [hasPivot,Prim.someIndex_spec]
  apply exists_congr
  intro j
  change (!(Prim.equal (v.get j) 0).1) = true ↔ _
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, Prim.equal_spec]

abbrev ProductRow (q dim : Fin k → Nat) := (i : Fin k) × Row (Scalar (q i)) (dim i)

def proposeBlock (F : ProductFields q) (t : ProductPoint q dim) (test : ProductPoint q dim → Prim Bool) (i : Fin k) :
    Prim (Option (ProductRow q dim)) := do
  let book ← F.field i
  let row ← learnBlock t i book test
  let nz ← hasPivot row.coeff
  Prim.branch nz (fun _ => Prim.ret (some ⟨i,row⟩)) (fun _ => Prim.ret none)

def discoverRow (F : ProductFields q) (order : List (Fin k)) (t : ProductPoint q dim)
    (test : ProductPoint q dim → Prim Bool) := Prim.firstSome (proposeBlock F t test) order

theorem discoverRow_value [∀ i, Fact (q i+1).Prime] (F : ProductFields q)
    (ok : ∀ i, (F.field i).1.Exact) (t : ProductPoint q dim)
    (test : ProductPoint q dim → Prim Bool) (pred : PolyMixed.Space (fun j => q j+1) dim → Bool)
    (h : ∀ x, (test x).1 = pred x.value) :
    (discoverRow F (List.finRange k) t test).1 = PolyMixed.discover pred t.value := by
  rw [discoverRow, Prim.firstSome_value, PolyMixed.discover]
  congr 1
  funext i
  let row := (learnBlock t i (F.field i).1 test).1
  have same : row = PolyMixed.learn i pred t.value := learnBlock_value t i (ok i) test pred h
  change (Prim.branch (hasPivot row.coeff).1 (fun _ => Prim.ret (some (⟨i,row⟩ : ProductRow q dim))) (fun _ => Prim.ret none)).1 = _
  rw [← same]
  cases nz : (hasPivot row.coeff).1 with
  | true =>
    have nonzero : ∃ j, row.coeff.get j ≠ 0 := (hasPivot_spec row.coeff).mp nz
    rw [ite_eq_left nonzero]; rfl
  | false =>
    have zero : ¬ ∃ j, row.coeff.get j ≠ 0 := fun e => Bool.noConfusion (nz.symm.trans ((hasPivot_spec _).mpr e))
    rw [ite_eq_right zero]; rfl

theorem discoverRow_cost (F : ProductFields q) (t : ProductPoint q dim) (test : ProductPoint q dim → Prim Bool)
    (Q N B : Nat) (pr : ∀ i, q i ≤ Q) (dims : ∀ i, dim i ≤ N) (h : ∀ x, (test x).2 ≤ B) :
    (discoverRow F (List.finRange k) t test).2 ≤
      1+k*((2+(2+recoveryBound Q N ((2+k*8)+(1+B)))+(2+N*9)+1)+4) := by
  apply (Prim.firstSome_cost (proposeBlock F t test) (List.finRange k)
    (2+(2+recoveryBound Q N ((2+k*8)+(1+B)))+(2+N*9)+1) ?_).trans_eq (by rw [List.length_finRange])
  intro i
  let book := (F.field i).1
  let row := (learnBlock t i book test).1
  have nz : (hasPivot row.coeff).2 ≤ 2+dim i*9 := Prim.someIndex_cost _ 3 (fun _ => Nat.le_refl 3)
  have lc := learnBlock_cost t i book test B h
  have big : recoveryBound (q i) (dim i) ((2+k*8)+(1+B)) ≤ recoveryBound Q N ((2+k*8)+(1+B)) := by
    unfold recoveryBound; gcongr <;> first | exact dims _ | exact pr _
  have nle := Nat.mul_le_mul_right 9 (dims i)
  change 2+((learnBlock t i book test).steps+((hasPivot row.coeff).steps+(Prim.branch (hasPivot row.coeff).1 _ _).steps)) ≤ _
  cases (hasPivot row.coeff).1 <;> simp only [Prim.branch,Prim.ret] <;> omega

end ZhukCSP.StoredGaussian
