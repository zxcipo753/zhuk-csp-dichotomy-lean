import ZhukCSP.PrimCatalog
import ZhukCSP.PrimComponents
import ZhukCSP.PrimProjection
import ZhukCSP.PolyDomainRound

namespace ZhukCSP.Stored
open Search PolyPreprocess

def domainEq (D E : Board n d Bool) :=
  Prim.every n fun v => Prim.every d fun a => do
    let x ← atCell D (v,a)
    let y ← atCell E (v,a)
    Prim.branch x (fun _ => Prim.ret y) (fun _ => Prim.negate y)

theorem domainEq_spec (D E : Board n d Bool) :
    (domainEq D E).1 = true ↔ domainSet D = domainSet E := by
  have cell (x y : Bool) : (Prim.branch x (fun _ => Prim.ret y) (fun _ => Prim.negate y)).1 = true ↔
      (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  rw [domainEq,Prim.every_spec]
  simp only [Prim.every_spec]
  change (∀ v a, (Prim.branch (atCell D (v,a)).1 (fun _ => Prim.ret (atCell E (v,a)).1)
    (fun _ => Prim.negate (atCell E (v,a)).1)).1 = true) ↔ _
  simp only [cell,←domain_mem]
  exact ⟨fun h => Finset.ext (fun z => h z.1 z.2),fun e v a => by rw [e]⟩

def isLive (qs : Vector (Constraint n d) m) (D : Board n d Bool) :=
  Prim.both (Prim.every n (fun v => Prim.someIndex d (fun a => atCell D (v,a)))) fun _ =>
    Prim.allVec qs fun q => Prim.anyList (q.valid D) q.tuples

theorem isLive_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    (isLive qs D).1 = locallyInhabited (network qs) (domainSet D) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isLive,Prim.both_spec,Prim.every_spec,Prim.someIndex_spec,Prim.allVec_spec,Prim.anyList_spec,
    locallyInhabited,Bool.and_eq_true,List.all_eq_true,decide_eq_true_iff,domain_mem]
  apply and_congr_right
  intro _
  constructor
  · intro all q mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨v,hv,hit⟩ := all i
    exact ⟨v.get,((qs.get i).valid_spec D v hv).mp hit⟩
  · intro all i
    obtain ⟨t,live⟩ := all (qs.get i).table (List.mem_ofFn.mpr ⟨i,rfl⟩)
    obtain ⟨v,hv,e⟩ := List.mem_map.mp (List.mem_toFinset.mp live.1)
    subst t
    exact ⟨v,hv,((qs.get i).valid_spec D v hv).mpr live⟩

def isTiny (D : Board n d Bool) :=
  Prim.every n fun v => Prim.every d fun a => Prim.whenTrue (atCell D (v,a)) fun _ =>
    Prim.every d fun b => Prim.whenTrue (atCell D (v,b)) fun _ => Prim.equal a b

theorem isTiny_spec (D : Board n d Bool) : (isTiny D).1 = true ↔ PolySolve.largest (domainSet D) ≤ 1 := by
  simp only [isTiny, Prim.every_spec, Prim.whenTrue_spec, Prim.equal_spec, ← domain_mem, PolySolve.largest,
    Finset.sup_le_iff,Finset.mem_univ,forall_const]
  apply forall_congr'
  intro v
  refine ⟨fun h => Finset.card_le_one.mpr (fun a ha b hb => h a ((Finset.mem_filter.mp ha).2) b ((Finset.mem_filter.mp hb).2)),
    fun h a ha b hb => Finset.card_le_one.mp h a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩

def indices (n : Nat) := flattenBefore (fun i : Fin n => Prim.cons i []) n (Nat.le_refl _) []

theorem indices_value (n : Nat) : (indices n).1 = List.finRange n := by
  rw [indices,flattenBefore_value]
  simp [Prim.cons]

theorem indices_cost (n : Nat) : (indices n).2 ≤ 1+n*9 :=
  flattenBefore_cost _ _ _ _ 1 1 (fun _ => Nat.le_refl 1) (fun _ => Nat.le_refl 1)

def findRoot (qs : Vector (Constraint n d) m) (D : Board n d Bool) :=
  Prim.seq (indices n) (findStored (reachableSplit qs D))

theorem findRoot_spec (qs : Vector (Constraint n d) m) (D : Board n d Bool) :
    (findRoot qs D).1 = (List.finRange n).find? (PolyNonlinked.canSplit (network qs) (domainSet D)) := by
  change (findStored _ (indices n).1).1 = _
  rw [indices_value,findStored_result]
  exact congrArg (fun f => (List.finRange n).find? f) (funext (reachableSplit_spec qs D))

def filterStored (f : α → Prim Bool) : List α → Prim (List α) :=
  Prim.listRec (fun _ => Prim.ret []) fun x next => do
    let keep ← Prim.call fun _ => f x
    let xs ← next ()
    Prim.branch keep (fun _ => Prim.cons x xs) (fun _ => Prim.ret xs)

theorem filterStored_value (f : α → Prim Bool) (xs : List α) :
    (filterStored f xs).1 = xs.filter (fun x => (f x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Prim.branch (f x).1 _ _).1 = _
    cases e : (f x).1 with
    | false =>
      change (filterStored f xs).1 = _
      simpa only [List.filter,e] using ih
    | true =>
      change x :: (filterStored f xs).1 = _
      simpa only [List.filter,e] using congrArg (x :: ·) ih

def packed (c : Candidate n d) : Fin n × LocalCut d := (c.v,packCut c.cut)

def candidatesAt (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) (v : Fin n) :=
  Prim.seq (readFibre tree D v) fun leaf => Prim.seq Prim.tag fun _ =>
    match leaf.cut with
    | none => Prim.ret []
    | some cut => Prim.cons (v,cut) []

def candidates (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) :=
  flattenBefore (candidatesAt tree D) n (Nat.le_refl _) []

theorem candidates_spec (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (candidates (prepareFibre C) D).1 = (options (domainSet D) (lookup C.cuts)).map packed := by
  unfold candidates
  rw [flattenBefore_value]
  simp only [List.take_of_length_le List.length_finRange.le,List.append_nil,options]
  have go (vs : List (Fin n)) : vs.flatMap (fun i => (candidatesAt (prepareFibre C) D i).1) =
      (vs.filterMap (fun v => (lookup C.cuts (fibre (domainSet D) v)).map (Candidate.mk v))).map packed := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,List.filterMap_cons]
      change (match (readFibre (prepareFibre C) D v).result.cut with
        | none => Prim.ret [] | some cut => Prim.cons (v,cut) []).1 ++ _ = _
      rw [readFibre_spec,ih]
      cases lookup C.cuts (fibre (domainSet D) v) <;> rfl
  exact go _

private def binary : CutKind → Bool | .binary => true | _ => false
private def early : CutKind → Bool | .binary | .central => true | _ => false
private def isPC : CutKind → Bool | .pc => true | _ => false

def kindTest (flag : CutKind → Bool) (c : Fin n × LocalCut d) :=
  Prim.seq Prim.tag fun _ => Prim.ret (flag c.2.kind)

private theorem find_packed (p : CutKind → Bool) (xs : List (Candidate n d)) :
    (findStored (kindTest p) (xs.map packed)).1 = (xs.find? (fun c => p c.cut.kind)).map packed := by
  rw [findStored_result,List.find?_map]
  rfl

private theorem filter_packed (p : CutKind → Bool) (xs : List (Candidate n d)) :
    (filterStored (kindTest p) (xs.map packed)).1 = (xs.filter (fun c => p c.cut.kind)).map packed := by
  rw [filterStored_value,List.filter_map]
  rfl

/-- The preferred binary list precedes all candidates. A PC cut is attempted
only after scanning the complete preferred list for binary and central cuts. -/
def selectCut (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) := do
  let opts ← candidates tree D
  let ba ← filterStored (kindTest binary) opts
  let pref ← copyOnto opts ba
  let first ← findStored (kindTest early) pref
  let _ ← Prim.tag
  match first with
  | some c => Prim.ret (some c)
  | none => findStored (kindTest isPC) pref

theorem selectCut_spec (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (selectCut (prepareFibre C) D).1 = (pick (domainSet D) (lookup C.cuts)).map packed := by
  let opts := options (domainSet D) (lookup C.cuts)
  let pref := preferred (domainSet D) (lookup C.cuts)
  have is_binary (c : Candidate n d) : binary c.cut.kind = decide (c.cut.kind = .binary) := by cases c.cut.kind <;> rfl
  have is_early (c : Candidate n d) : early c.cut.kind = decide (priority c.cut.kind < 2) := by cases c.cut.kind <;> rfl
  have is_pc (c : Candidate n d) : isPC c.cut.kind = decide (c.cut.kind = .pc) := by cases c.cut.kind <;> rfl
  let xs := (candidates (prepareFibre C) D).1
  let ys := (copyOnto xs (filterStored (kindTest binary) xs).1).1
  have ys_eq : ys = pref.map packed := by
    change (copyOnto xs (filterStored (kindTest binary) xs).1).1 = _
    rw [copyOnto_value, show xs = opts.map packed from candidates_spec C D,filter_packed]
    simp only [is_binary, List.map_append, pref, preferred, opts]
  change (match (findStored (kindTest early) ys).1 with
    | some c => Prim.ret (some c) | none => findStored (kindTest isPC) ys).1 = _
  rw [ys_eq,find_packed]
  simp only [is_early]
  unfold pick
  change _ = ((pref.find? _).orElse _).map packed
  cases pref.find? (fun c => decide (priority c.cut.kind < 2)) with
  | some c => rfl
  | none =>
    change (findStored (kindTest isPC) (pref.map packed)).result = _
    rw [find_packed]
    simp only [is_pc,Option.orElse_none]
    rfl

theorem domainEq_cost (D E : Board n d Bool) :
    (domainEq D E).2 ≤ 1+n*(1+d*(6+5)+5) := by
  apply Prim.every_cost
  intro v
  apply Prim.every_cost
  intro a
  change 2+(2+(Prim.branch (atCell D (v,a)).1 _ _).steps) ≤ 6
  cases (atCell D (v,a)).1 with
  | true => exact Nat.le_succ 5
  | false => exact Nat.le_refl 6

theorem isTiny_cost (D : Board n d Bool) :
    (isTiny D).2 ≤ 1+n*(1+d*(3+(1+d*(4+5))+5)+5) := by
  apply Prim.every_cost; intro v
  apply Prim.every_cost; intro a
  apply (Prim.whenTrue_cost _ _).trans
  apply Nat.add_le_add_left
  apply Prim.every_cost; intro b
  exact Prim.whenTrue_cost .. 

def liveBound (n m d k r : Nat) :=
  (1+n*(2+d*(2+6)+5))+1+(2+m*(1+r*(validBound k+4)+6))

theorem isLive_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : Bounded qs k r) :
    (isLive qs D).2 ≤ liveBound n m d k r := by
  apply (Prim.both_cost _ _).trans
  apply Nat.add_le_add
  · apply Nat.add_le_add_right
    apply Prim.every_cost
    exact fun _ => Prim.someIndex_cost _ 2 (fun _ => Nat.le_refl 2)
  · let f (q : Constraint n d) := Prim.anyList (q.valid D) q.tuples
    have row (i : Fin m) : (f (qs.get i)).2 ≤ 1+r*(validBound k+4) := by
      let q := qs.get i
      apply (Prim.anyList_cost (q.valid D) q.tuples _ (q.valid_cost D)).trans
      obtain ⟨h1,h2⟩ := b i; change q.arity ≤ k at h1; change q.tuples.length ≤ r at h2
      unfold validBound; gcongr
    let ck (i : Fin m) := Prim.seq (Prim.read qs i) f
    have z := Prim.allBelow_cost ck m (Nat.le_refl _) (1+(1+r*(validBound k+4)))
      (fun i => Nat.add_le_add_left (row i) 1)
    change 1+(Prim.allBelow ck qs.toArray.size _).steps ≤ _
    simp only [qs.size_toArray]
    rw [show 1+(1+r*(validBound k+4))+5 = (1+r*(validBound k+4))+6 by omega] at z
    omega

def rootBound (n m d k r : Nat) := (1+n*9)+(1+n*(splitBound n m d k r+4))

theorem findRoot_cost (qs : Vector (Constraint n d) m) (D : Board n d Bool) (b : Bounded qs k r) :
    (findRoot qs D).2 ≤ rootBound n m d k r := by
  change (indices n).steps + (findStored _ (indices n).1).steps ≤ _
  rw [indices_value]
  apply Nat.add_le_add (indices_cost n)
  simpa only [List.length_finRange] using
    findStored_cost (reachableSplit qs D) (List.finRange n) _ (fun v => reachableSplit_cost qs D v b)

theorem filterStored_cost (f : α → Prim Bool) (xs : List α) (B : Nat) (h : ∀ x, (f x).2 ≤ B) :
    (filterStored f xs).2 ≤ 1+xs.length*(B+5) := by
  induction xs with
  | nil => simp [filterStored,Prim.listRec, Prim.ret]
  | cons x xs ih =>
    have here := h x
    change 1+((1+(f x).steps)+((1+(filterStored f xs).steps)+(Prim.branch (f x).1 _ _).steps)) ≤ _
    rw [List.length_cons,Nat.succ_mul]
    cases (f x).1 <;> simp only [Prim.branch,Prim.cons,Prim.ret] <;> omega

private theorem candidatesAt_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) (i : Fin n) :
    (candidatesAt (prepareFibre C) D i).2 ≤ (1+d*6)+2 := by
  let cell := readFibre (prepareFibre C) D i
  have h : cell.steps ≤ 1+d*6 := readFibre_cost C D i
  change cell.steps+(1+(match cell.result.cut with | none => Prim.ret [] | some c => Prim.cons (i,c) []).steps) ≤ _
  cases cell.result.cut <;> simp only [Prim.ret,Prim.cons] <;> omega

private theorem candidatesAt_length (tree : LookupTree (Fin d) (FibreData d)) (D : Board n d Bool) (i : Fin n) :
    (candidatesAt tree D i).1.length ≤ 1 := by
  change (match (readFibre tree D i).1.cut with | none => Prim.ret [] | some c => Prim.cons (i,c) []).result.length ≤ 1
  cases (readFibre tree D i).1.cut with
  | none => exact Nat.zero_le 1
  | some => exact Nat.le_refl 1

def selectBound (n d : Nat) :=
  (1+n*((1+d*6+2)+(1+3)+4))+
    ((1+n*6)+((1+n*3)+((1+(n+n)*5)+(1+(1+(n+n)*5)))))

theorem selectCut_cost (C : PolyPreprocess.Catalog d) (D : Board n d Bool) :
    (selectCut (prepareFibre C) D).2 ≤ selectBound n d := by
  let cs := candidates (prepareFibre C) D
  let ba := filterStored (kindTest binary) cs.1
  let both := copyOnto cs.1 ba.1
  let earlyHit := findStored (kindTest early) both.1
  let lateHit := findStored (kindTest isPC) both.1
  have cc : cs.steps ≤ 1+n*((1+d*6+2)+(1+3)+4) :=
    flattenBefore_cost _ _ _ _ _ 1 (candidatesAt_cost C D) (candidatesAt_length _ D)
  have cnt : cs.1.length ≤ n := by
    change (candidates _ D).1.length ≤ n
    rw [candidates_spec,List.length_map]
    exact (List.length_filterMap_le ..).trans_eq List.length_finRange
  have bc := filterStored_cost (kindTest binary) cs.1 1 (fun _ => Nat.le_refl 1)
  change ba.steps ≤ _ at bc
  have nb : ba.1.length ≤ n := by
    change (filterStored _ cs.1).1.length ≤ n
    rw [filterStored_value]; exact (List.length_filter_le ..).trans cnt
  have cp := copyOnto_cost ba.1 cs.1
  change both.steps ≤ _ at cp
  have nboth : both.1.length ≤ n+n := by
    change (copyOnto cs.1 ba.1).1.length ≤ n+n
    rw [copyOnto_value,List.length_append]; omega
  have eh := findStored_cost (kindTest early) both.1 1 (fun _ => Nat.le_refl 1)
  have lh := findStored_cost (kindTest isPC) both.1 1 (fun _ => Nat.le_refl 1)
  change earlyHit.steps ≤ _ at eh
  change lateHit.steps ≤ _ at lh
  change cs.steps+(ba.steps+(both.steps+(earlyHit.steps+(1+(match earlyHit.result with
    | some c => Prim.ret (some c) | none => lateHit).steps)))) ≤ _
  unfold selectBound
  cases earlyHit.result <;> simp only [Prim.ret] <;> omega

end ZhukCSP.Stored
