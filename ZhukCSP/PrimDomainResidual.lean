import ZhukCSP.PrimLinearResidual
import ZhukCSP.PrimAffineRows

namespace ZhukCSP.Stored

open Search PolyPreprocess PolySolve

/-- Check a stored assignment against a residual board and all its active tables. -/
def satisfiesFrame (q : Frame n d) (s : Vector (Fin d) n) : Prim Bool :=
  Prim.both (Prim.every n (fun v => Prim.seq (Prim.read s v) (fun a => atCell q.dom (v,a)))) fun _ =>
    Prim.allVec q.rows fun c => Prim.anyList (tupleMatch s c.scope) c.tuples

theorem satisfiesFrame_spec (q : Frame n d) (s : Vector (Fin d) n) :
    (satisfiesFrame q s).1 = true ↔ NetworkSolution (listNetwork (network q.rows)) (domainSet q.dom) s.get := by
  rw [satisfiesFrame,Prim.both_spec,Prim.every_spec,Prim.allVec_spec]
  change ((∀ v, (atCell q.dom (v,s.get v)).1 = true) ∧ _) ↔ _
  simp only [←domain_mem,Prim.anyList_spec,tupleMatch_spec]
  apply and_congr_right
  intro _
  have row (c : Constraint n d) : (∃ t ∈ c.tuples, t.get = s.get ∘ c.scope.get) ↔ c.table.Satisfied s.get :=
    (List.mem_toFinset.trans List.mem_map).symm
  simp only [row]
  classical
  have h := exists_row q.rows (fun c => ¬ c.Satisfied s.get)
  exact ⟨fun all j => by_contra fun no => (h.mpr ⟨j,no⟩).elim (fun i miss => miss (all i)),
    fun all i => by_contra fun no => (h.mp ⟨i,no⟩).elim (fun j miss => miss (all j))⟩

/-- Total implementation of the residual query by enumerating physical assignments. -/
def searchResidual : Residual n d := fun _ q =>
  Prim.seq (Stored.search d n (satisfiesFrame q)) fun answer => Prim.ret (.inl answer)

theorem searchResidual_spec (child : Frame n d → Prim Bool) (q : Frame n d) :
    ∃ b, (searchResidual child q).1 = .inl b ∧ (b = true ↔ Sat (network q.rows) (domainSet q.dom)) := by
  refine ⟨_,rfl,(search_spec ..).trans ?_⟩
  simp only [satisfiesFrame_spec]
  exact ⟨fun ⟨s,h⟩ => ⟨s.get,h⟩,fun ⟨s,h⟩ => ⟨Vector.ofFn s, by
    simpa only [show (Vector.ofFn s).get = s from funext (get_ofFn s)] using h⟩⟩

theorem searchResidual_rejection_cost (child : Frame n d → Prim Bool) (q : Frame n d)
    (unsat : ¬ Sat (network q.rows) (domainSet q.dom)) : d^n ≤ (searchResidual child q).2 := by
  apply (search_rejection_cost d n (satisfiesFrame q) _).trans (Nat.le_add_right _ 0)
  exact fun s => Bool.eq_false_iff.mpr (fun yes => unsat ⟨s.get,(satisfiesFrame_spec q s).mp yes⟩)

private def satDec (qs : Input n d) (D : State n d) : Decidable (Sat qs D) := by
  unfold Sat NetworkSolution InDomain Table.Satisfied
  infer_instance

private def satModel : ModelResidual n d := fun _ qs D =>
  .inl (@decide (Sat qs D) (satDec qs D))

theorem searchResidual_agrees (n d k r : Nat) :
    ResidualAgrees (searchResidual (n := n) (d := d)) satModel k r := by
  intro child sub _ q _
  obtain ⟨b,value,equ⟩ := searchResidual_spec child q
  rw [value]
  exact congrArg Sum.inl (Bool.eq_iff_iff.mpr (equ.trans (@decide_eq_true_iff _ (satDec _ _)).symm))

theorem searchResidual_valid (C : PolyPreprocess.Catalog d) (n k : Nat) :
    ResidualValid C (satModel (n := n)) k :=
  fun _ _ _ qs D _ _ _ _ _ => @decide_eq_true_iff _ (satDec qs D)

/-- The list of tuples at each fixed arity is prepared once. A residual can
reconstruct any input relation in a fixed order by testing these tuples. -/
structure TupleBook (d k : Nat) where
  entries : Vector ((h : Fin (k+1)) × List (Vector (Fin d) h.val)) (k+1)
  tag : ∀ i, (entries.get i).1 = i

def tupleWords (d h : Nat) : List (Vector (Fin d) h) :=
  (PolyWeakening.ordered (Finset.univ : Finset (Tuple (Fin d) h))).map Vector.ofFn

theorem tupleWords_all (v : Vector (Fin d) h) : v ∈ tupleWords d h :=
  List.mem_map.mpr ⟨v.get,(Crucial.mem_ordered ..).mpr (Finset.mem_univ _),Vector.ext (fun i hi => get_ofFn v.get ⟨i,hi⟩)⟩

theorem tupleWords_length (d h : Nat) : (tupleWords d h).length = d^h := by
  have len {α : Type} [Encodable α] (U : Finset α) : (PolyWeakening.ordered U).length = U.card := by
    unfold PolyWeakening.ordered; exact Finset.length_sort _
  rw [tupleWords,List.length_map,len,Finset.card_univ]; simp

def prepareTuples (d k : Nat) : TupleBook d k where
  entries := Vector.ofFn fun i => ⟨i,tupleWords d i.val⟩
  tag i := congrArg Sigma.fst (get_ofFn _ i)

def TupleBook.get (B : TupleBook d k) (i : Fin (k+1)) : Prim (List (Vector (Fin d) i.val)) :=
  Prim.seqEq (Prim.readOperand B.entries i) fun e h =>
    Prim.ret (cast (congrArg (fun j : Fin (k+1) => List (Vector (Fin d) j.val)) ((congrArg Sigma.fst h).trans (B.tag i))) e.2)

theorem prepareTuples_get (d k : Nat) (i : Fin (k+1)) : ((prepareTuples d k).get i).1 = tupleWords d i.val := by
  let entry (j : Fin (k+1)) : (h : Fin (k+1)) × List (Vector (Fin d) h.val) := ⟨j,tupleWords d j.val⟩
  have unpack (v : (h : Fin (k+1)) × List (Vector (Fin d) h.val)) (e : v = entry i) :
      cast (congrArg (fun j : Fin (k+1) => List (Vector (Fin d) j.val)) (congrArg Sigma.fst e)) v.2 = tupleWords d i.val := by subst v; rfl
  exact unpack _ (get_ofFn entry i)

def recordTable (q : Table (Fin n) (Fin d)) : Constraint n d :=
  ⟨q.arity,Vector.ofFn q.scope,(tupleWords d q.arity).filter (fun v => decide (v.get ∈ q.rows))⟩

theorem recordTable_table (q : Table (Fin n) (Fin d)) : (recordTable q).table = q := by
  obtain ⟨h,f,R⟩ := q
  have scope : (Vector.ofFn f).get = f := funext (get_ofFn f)
  dsimp only [recordTable,Constraint.table]
  rw [scope]; apply congrArg (Table.mk h f)
  ext t
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  · intro h
    let s := Vector.ofFn t
    have eqn : s.get = t := funext (get_ofFn t)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨tupleWords_all s,decide_eq_true (eqn ▸ h)⟩,eqn⟩)

def normalizeRow (book : TupleBook d k) (q : Constraint n d) (arity : q.arity ≤ k) : Prim (Constraint n d) := do
  let words ← book.get ⟨q.arity,Nat.lt_succ_of_le arity⟩
  let tuples ← filterStored (fun v => Prim.anyList (tupleEq v) q.tuples) words
  return {q with tuples := tuples}

theorem normalizeRow_value (q : Constraint n d) (arity : q.arity ≤ k) :
    (normalizeRow (prepareTuples d k) q arity).1 = recordTable q.table := by
  have scope : Vector.ofFn q.scope.get = q.scope := Vector.ext (fun i hi => get_ofFn q.scope.get ⟨i,hi⟩)
  let test (v : Vector (Fin d) q.arity) := Prim.anyList (tupleEq v) q.tuples
  have same (v : Vector (Fin d) q.arity) : (test v).1 = Decidable.decide (v.get ∈ (q.tuples.map Vector.get).toFinset) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff]
    exact (Prim.anyList_spec ..).trans ((show (∃ z ∈ q.tuples, (tupleEq v z).1 = true) ↔ v ∈ q.tuples by simp [tupleEq_spec]).trans (Crucial.in_relation q.tuples v).symm)
  change Constraint.mk q.arity q.scope ((filterStored test ((prepareTuples d k).get ⟨q.arity,Nat.lt_succ_of_le arity⟩).1).1) = recordTable q.table
  rw [prepareTuples_get,filterStored_value]
  dsimp only [recordTable,Constraint.table]; rw [scope,funext same]

def normalizeRowBound (d k r : Nat) := 2+(1+((d+1)^k)*((1+r*((2+k*8)+4))+5))

theorem normalizeRow_cost (q : Constraint n d) (ha : q.arity ≤ k) (hr : q.tuples.length ≤ r) :
    (normalizeRow (prepareTuples d k) q ha).2 ≤ normalizeRowBound d k r := by
  let words := ((prepareTuples d k).get ⟨q.arity,Nat.lt_succ_of_le ha⟩).1
  let test (v : Vector (Fin d) q.arity) := Prim.anyList (tupleEq v) q.tuples
  have each v : (test v).2 ≤ 1+r*((2+k*8)+4) :=
    (Prim.anyList_cost _ _ (2+q.arity*8) (tupleEq_cost v)).trans (by gcongr)
  have count : words.length ≤ (d+1)^k := by
    dsimp only [words]; rw [prepareTuples_get,tupleWords_length]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) ha)
  have scan := (filterStored_cost test words _ each).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) 1)
  change 2+((filterStored test words).steps+0) ≤ _
  exact Nat.add_le_add_left scan 2

def normalizeFrame (B : TupleBook d k) (q : Frame n d) (arity : ∀ i, (q.rows.get i).arity ≤ k) : Prim (Frame n d) := do
  let rows ← Prim.tabulate q.rowCount fun i => Prim.seqEq (Prim.read q.rows i) fun row h => normalizeRow B row (h ▸ arity i)
  return {q with rows := rows}

def recordBoard (D : State n d) : Board n d Bool := Vector.ofFn fun v => Vector.ofFn fun a => decide ((v,a) ∈ D)

def recordFrame (qs : Input n d) (D : State n d) : Frame n d :=
  ⟨qs.length,Vector.ofFn (fun i => recordTable (qs.get i)),recordBoard D⟩

theorem recordBoard_set (D : State n d) : domainSet (recordBoard D) = D := by
  ext z; rw [domain_mem]
  change ((recordBoard D).get z.1).get z.2 = true ↔ _
  rw [recordBoard,get_ofFn,get_ofFn,decide_eq_true_iff]

theorem recordBoard_of_set (D : Board n d Bool) : recordBoard (domainSet D) = D := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  let v : Fin n := ⟨i,hi⟩; let a : Fin d := ⟨j,hj⟩
  change ((recordBoard _).get v).get a = (D.get v).get a
  rw [recordBoard,get_ofFn,get_ofFn]
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (domain_mem D (v,a)))

theorem recordFrame_network (qs : Input n d) (D : State n d) : network (recordFrame qs D).rows = qs := by
  change List.ofFn (fun i => ((Vector.ofFn (fun i => recordTable (qs.get i))).get i).table) = _
  simpa only [get_ofFn,recordTable_table] using List.ofFn_get qs

theorem recordFrame_cap {qs : Input n d} (D : State n d) (arity : PolyWeakening.ArityBound k qs)
    (budget : (d+1)^k ≤ r) : Bounded (recordFrame qs D).rows k r := by
  intro i; change Fin qs.length at i; dsimp only [recordFrame]; rw [get_ofFn]
  have small := arity _ (qs.get_mem i)
  refine ⟨small,?_⟩
  exact (List.length_filter_le ..).trans ((tupleWords_length d (qs.get i).arity) ▸
    ((Nat.pow_le_pow_left (Nat.le_succ d) _).trans ((Nat.pow_le_pow_right (by omega) small).trans budget)))

theorem frame_eq {p q : Frame n d} (rows : p.rows.toList = q.rows.toList) (board : p.dom = q.dom) : p = q := by
  obtain ⟨m,R,D⟩ := p; obtain ⟨l,S,E⟩ := q
  have size : m = l := by simpa only [Vector.length_toList] using congrArg List.length rows
  subst l; dsimp only at board; subst E
  exact congrArg (fun t => Frame.mk m t D) (Vector.toList_inj.mp rows)

theorem normalizeFrame_value (q : Frame n d) (arity : ∀ i, (q.rows.get i).arity ≤ k) :
    (normalizeFrame (prepareTuples d k) q arity).1 = recordFrame (network q.rows) (domainSet q.dom) := by
  apply frame_eq _ (recordBoard_of_set q.dom).symm
  let qs := network q.rows
  change (Prim.tabulate _ _).1.toList = (Vector.ofFn (fun i => recordTable (qs.get i))).toList
  apply List.ext_getElem
  · simp only [Vector.length_toList,qs,network,List.length_ofFn]; rfl
  · intro i hi hr
    have size : (normalizeFrame (prepareTuples d k) q arity).1.rowCount = q.rowCount := rfl
    let u : Fin q.rowCount := ⟨i,by simpa only [Vector.length_toList,size] using hi⟩
    let j : Fin qs.length := ⟨i,by simpa only [Vector.length_toList] using hr⟩
    change (Prim.tabulate _ _).1.get u = (Vector.ofFn (fun i => recordTable (qs.get i))).get j
    rw [Prim.tabulate_get,get_ofFn]
    exact (normalizeRow_value (q.rows.get u) (arity u)).trans (congrArg recordTable (Crucial.occurrence_table (rows := q.rows) u).symm)

def orderedResidual (B : TupleBook d k) (r : Nat) (linear : Residual n d) : Residual n d := fun child q =>
  guarded q.rows k r (.inl false) fun cap => Prim.seq (normalizeFrame B q (fun i => (cap i).1)) (linear child)

theorem orderedResidual_value (r : Nat) (linear : Residual n d) (child : Frame n d → Prim Bool)
    (q : Frame n d) (cap : Bounded q.rows k r) :
    (orderedResidual (prepareTuples d k) r linear child q).1 =
      (linear child (recordFrame (network q.rows) (domainSet q.dom))).1 := by
  rw [orderedResidual,guarded_value _ cap]
  exact congrArg (fun Q => (linear child Q).1) (normalizeFrame_value q _)

theorem orderedResidual_polynomial {linear : ∀ {n}, Residual n d} (h : ResidualPolynomial @linear k r)
    (sufficient : (d+1)^k ≤ r) :
    ResidualPolynomial (fun {n} => orderedResidual (prepareTuples d k) r (linear (n := n))) k r := by
  intro f hf
  obtain ⟨g,hg,bound⟩ := h f hf
  let rowCost := normalizeRowBound d k r
  let head (m : Nat) := (2+m*(6+r*4+6))+1+(2+m*((1+rowCost)+5))
  have ph : PolyBound (fun _ m => head m) := by
    apply bound_add (bound_add (bound_add (bound_const _) (bound_mul bound_rows (bound_const _))) (bound_const _))
    exact bound_add (bound_const _) (bound_mul bound_rows (bound_const _))
  refine ⟨fun n m => head m + g n m,bound_add ph hg,fun {n} child hc q cap => ?_⟩
  unfold orderedResidual
  apply (guarded_cost _ _ _ _ _ ((2+q.rowCount*((1+rowCost)+5))+g n q.rowCount) ?_).trans (by dsimp [head]; omega)
  intro bounded
  let B := prepareTuples d k
  let ar := fun i => (bounded i).1
  let new := (normalizeFrame B q ar).1
  have prep : (normalizeFrame B q ar).2 ≤ 2+q.rowCount*((1+rowCost)+5) := by
    change (Prim.tabulate _ _).steps+0 ≤ _
    exact Prim.tabulate_cost _ (1+rowCost) (fun i => Nat.add_le_add_left (normalizeRow_cost _ (ar i) (bounded i).2) 1)
  have size : new.rowCount = q.rowCount := rfl
  have boundedNew : Bounded new.rows k r := by
    rw [show new = _ from normalizeFrame_value q ar]
    exact recordFrame_cap _ (stored_arity _ cap) sufficient
  exact Nat.add_le_add prep (size ▸ bound child hc new boundedNew)

inductive ResidualMethod (d k : Nat) where
  | nonlinear
  | search (weak : WeakeningBook d k)
  | linear (book : LinearBook d k) (tuples : TupleBook d k)

def ResidualMethod.run (tables : DomainTables d k) : ResidualMethod d k → Residual n d
  | .nonlinear => noLinear
  | .linear book tuples => orderedResidual tuples tables.tupleLimit (linearResidual tables book)
  | .search W => regularFirst W tables.tupleLimit (atOrigin tables.fibres searchResidual)

/-- The program data contain finite tables. The two interpreters are fixed
definitions, including all input-dependent control flow. -/
inductive DecisionProgram {S : Signature} (symbols : Fin t ≃ S.Sym) where
  | domains {d k : Nat} (decoder : Decoder symbols d) (tables : DomainTables d k) (height : Nat) (method : ResidualMethod d k)
  | equations {p : Nat} (rows : StoredGaussian.Equations symbols p) (field : StoredGaussian.FieldBook p)

def DecisionProgram.solve {S : Signature} {symbols : Fin t ≃ S.Sym}
    (P : DecisionProgram symbols) (xs : Vector (PolyExplicit.Row symbols n) m) : Prim Bool := do
  let _ ← Prim.tag
  match P with
  | .domains B tables height method =>
    Prim.seq Prim.tag fun _ => B.runDomain tables (fun {n} => ResidualMethod.run (n := n) tables method) height xs
  | .equations E F => E.run F xs

variable {S : Signature} {symbols : Fin t ≃ S.Sym}

def preparedDecision (B : Book symbols d) (C : PolyPreprocess.Catalog d) (method : ResidualMethod d (Decoder.ofBook B).maxArity) :
    DecisionProgram symbols :=
  let decoder := Decoder.ofBook B
  let k := decoder.maxArity
  .domains decoder (DomainTables.prepare C k decoder.domainTupleLimit) (PolyMeter.depth d k) method

theorem prepared_search_correct {T : Template S (Fin d)} (B : Book symbols d) (ok : B.Exact T)
    (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (xs : Vector (PolyExplicit.Row symbols n) m) :
    ((preparedDecision B C (.search (prepareWeakening C.apply (Decoder.ofBook B).maxArity))).solve xs).1 = true ↔ Solvable T (PolyExplicit.instanceOf xs) :=
  Decoder.runDomain_spec B ok C cert (fun {n} =>
    regularFirst (prepareWeakening C.apply (Decoder.ofBook B).maxArity) (Decoder.ofBook B).domainTupleLimit
      (atOrigin (prepareFibre C) (searchResidual (n := n))))
    (fun {n} => regularModel C.apply (atOriginModel C (satModel (n := n))))
    (fun n => regularFirst_agrees C.apply (le_max_right ..) (atOrigin_agrees C _ _ (searchResidual_agrees n d _ _)))
    (fun n => regularFirst_valid C cert (atOrigin_valid C cert _ (searchResidual_valid C n _))) xs

theorem prepared_nonlinear_correct {T : Template S (Fin d)} (B : Book symbols d) (ok : B.Exact T)
    (C : PolyPreprocess.Catalog d) (cert : C.Valid T) (nl : NonlinearDomains C.apply)
    (xs : Vector (PolyExplicit.Row symbols n) m) :
    ((preparedDecision B C .nonlinear).solve xs).1 = true ↔ Solvable T (PolyExplicit.instanceOf xs) :=
  Decoder.runDomain_spec B ok C cert (fun {n} => noLinear (n := n)) (fun {n} => noLinearModel (n := n))
    (fun n => noLinear_agrees n d _ _) (noLinear_valid C cert nl · _) xs

theorem prepared_nonlinear_polynomial (B : Book symbols d) (C : PolyPreprocess.Catalog d) :
    ∃ c e, ∀ {n m} (xs : Vector (PolyExplicit.Row symbols n) m),
      ((preparedDecision B C .nonlinear).solve xs).2 ≤ c*(n+m+1)^e := by
  let decoder := Decoder.ofBook B
  let k := decoder.maxArity
  let r := decoder.domainTupleLimit
  obtain ⟨c,e,bound⟩ := decoder.runDomain_polynomial C (fun {n} => noLinear (n := n))
    (noLinear_polynomial d k r) (PolyMeter.depth d k)
  refine ⟨2+c,e,fun {n m} xs => ?_⟩
  have cost := bound xs
  have pos : 1 ≤ (n+m+1)^e := Nat.one_le_pow _ _ (by omega)
  change 1+(1+(decoder.runDomain (DomainTables.prepare C k r) (fun {n} => noLinear (n := n)) (PolyMeter.depth d k) xs).steps) ≤ _
  rw [Nat.add_mul]
  omega

/-- Uniform bound for the whole recursive linear interpreter, including
input decoding, weakening, projection, component and parameter queries. -/
theorem prepared_linear_polynomial (B : Book symbols d) (C : PolyPreprocess.Catalog d)
    (ps : Vector Nat b) (F : StoredGaussian.ProductFields ps.get) :
    let program := preparedDecision B C (.linear ⟨prepareWeakening C.apply (Decoder.ofBook B).maxArity,b,ps,F,d.log2⟩ (prepareTuples d (Decoder.ofBook B).maxArity))
    ∃ c e, ∀ {n m} (xs : Vector (PolyExplicit.Row symbols n) m), (program.solve xs).2 ≤ c*(n+m+1)^e := by
  let decoder := Decoder.ofBook B
  let k := decoder.maxArity
  let r := decoder.domainTupleLimit
  let data : LinearBook d k := ⟨prepareWeakening C.apply k,b,ps,F,d.log2⟩
  obtain ⟨c,e,bound⟩ := decoder.runDomain_polynomial C (fun {n} => orderedResidual (prepareTuples d k) r (linearResidual (n := n) (DomainTables.prepare C k r) data))
    (orderedResidual_polynomial (linearResidual_polynomial C k r ps F d.log2) (le_max_right ..)) (PolyMeter.depth d k)
  refine ⟨2+c,e,fun {n m} xs => ?_⟩
  have cost := bound xs
  have positive : 1 ≤ (n+m+1)^e := Nat.one_le_pow _ _ (by omega)
  change 1+(1+(decoder.runDomain (DomainTables.prepare C k r) (fun {n} => orderedResidual (prepareTuples d k) r (linearResidual (n := n) (DomainTables.prepare C k r) data))
    (PolyMeter.depth d k) xs).steps) ≤ _
  rw [Nat.add_mul]
  omega

open PolyIrreducibility StoredGaussian

def recordedResult (linear : Residual n d) (child : Frame n d → Prim Bool) (qs : Input n d) (D : State n d) :=
  (linear child (recordFrame qs D)).1.map id domainSet

def decisionModel (C : Catalog d) (sub : Subsolver n d) (finish : Input n d → State n d → Bool ⊕ State n d) : Subsolver n d :=
  fun qs D => if qs = [] then emptyInput D else referenceLoop (referenceStep C sub qs) (finish qs) (n*d+1) D

theorem solveFrame_recorded_agrees (linear : Residual n d) (C : Catalog d) (child : Frame n d → Prim Bool)
    (sub : Subsolver n d) (agree : Agrees child sub k r) :
    Agrees (solveFrame (DomainTables.prepare C k r) (orderedResidual (prepareTuples d k) r linear) child)
      (decisionModel C sub (recordedResult linear child)) k r := by
  intro q cap
  let P := DomainTables.prepare C k r
  rw [solveFrame,emptyOr_value,decisionModel]
  by_cases emp : network q.rows = []
  · simp only [ite_eq_left emp]
  · simp only [ite_eq_right emp]
    rw [withShape_value q.rows (show Bounded q.rows k P.tupleLimit from cap)]
    apply domainLoop_value domainSet _ _ (referenceStep C sub (network q.rows)) (recordedResult linear child (network q.rows))
    · intro D
      have val := nonlinearRound_spec_bounded C q.rows D cap sub (fun rs X => child ⟨q.rowCount,rs,X⟩)
        (fun rs X hb => agree ⟨q.rowCount,rs,X⟩ hb)
      change ((frameRound P child q cap D).1).view = _ at val
      have mv (s : DomainResult (Board n d Bool)) : s.map domainSet = s.view := by cases s <;> rfl
      exact (mv _).trans val
    · intro D
      exact congrArg (Sum.map id domainSet) (orderedResidual_value r linear child {q with dom := D} cap)

def ResultValid (C : Catalog d) (qs : Input n d) (D : State n d) : Bool ⊕ State n d → Prop
  | .inl b => b = true ↔ Sat qs D
  | .inr E => E ⊂ D ∧ DomainsClosed (fun _ => C.apply) E ∧ (Sat qs E ↔ Sat qs D)

theorem recordedResult_valid {T : Template S (Fin d)} (C : Catalog d) (cert : C.Valid T)
    (ps : Vector Nat b) (reg : Registered ps d (C.excessArity+2)) (F : ProductFields ps.get)
    (ef : ∀ i, let _ : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩; (F.field i).1.Exact)
    (sufficient : (d+1)^k ≤ r) (child : Frame n d → Prim Bool) (sub : Subsolver n d)
    (agree : Agrees child sub k r) (ok : ChildCorrect sub C.apply k lim) (qs : Input n d) (D : State n d)
    (dom : DomainsClosed (fun _ => C.apply) D) (closed : ClosedInput C.apply qs) (bounds : PolyWeakening.ArityBound k qs)
    (room : recursionRank k qs D ≤ lim) (active : RoundValid C qs D .linear) :
    let linear := linearResidual (DomainTables.prepare C k r) ⟨prepareWeakening C.apply k,b,ps,F,d.log2⟩
    ResultValid C qs D (recordedResult linear child qs D) := by
  intro linear
  let q := recordFrame qs D
  have networkEq : network q.rows = qs := recordFrame_network qs D
  have domEq : domainSet q.dom = D := recordBoard_set D
  have f : LinearFrame C q k r child sub lim := ⟨cert.special,cert.priority,recordFrame_cap _ bounds sufficient,sufficient,
    domEq ▸ dom,networkEq ▸ closed,by rw [networkEq,domEq]; exact active,
    by rw [networkEq,domEq]; exact room,agree,ok⟩
  have result := linearResidual_valid C cert ps reg F ef q f
  change AnswerValid C.apply q (Sat (network q.rows) (domainSet q.dom)) (linear child q).1 at result
  change ResultValid C qs D ((linear child q).1.map id domainSet)
  cases out : (linear child q).1 with
  | inl ans =>
    rw [out] at result
    change ans = true ↔ Sat (network q.rows) (domainSet q.dom) at result
    rwa [networkEq,domEq] at result
  | inr E =>
    rw [out] at result
    obtain ⟨smaller,closedE,_⟩ := result
    rw [domEq] at smaller
    have same := linearResidual_agrees C cert ps reg F ef q f
    change (linearResidual (DomainTables.prepare C k r)
      ⟨prepareWeakening C.apply k,b,ps,F,d.log2⟩ child q).1 = .inr E at out
    rw [out] at same
    exact ⟨smaller,closedE,by simpa only [networkEq,domEq] using same⟩

theorem decisionModel_correct {T : Template S (Fin d)} (C : Catalog d) (cert : C.Valid T)
    (sub : Subsolver n d) (ok : ChildCorrect sub C.apply k lim) (finish : Input n d → State n d → Bool ⊕ State n d)
    (valid : ∀ qs D, DomainsClosed (fun _ => C.apply) D → ClosedInput C.apply qs → PolyWeakening.ArityBound k qs →
      recursionRank k qs D ≤ lim → RoundValid C qs D .linear → ResultValid C qs D (finish qs D)) :
    ChildCorrect (decisionModel C sub finish) C.apply k (lim+1) := by
  intro qs D ar cl dom room
  by_cases empty : qs = []
  · subst qs; simpa [decisionModel] using emptyInput_iff D
  have rank := Nat.le_of_lt_succ (room.resolve_left empty)
  let step := referenceStep C sub qs
  let lin := finish qs
  suffices go : ∀ fuel E, E ⊆ D → DomainsClosed (fun _ => C.apply) E → E.card < fuel →
      (referenceLoop step lin fuel E = true ↔ Sat qs E) by
    simp only [decisionModel,ite_eq_right empty]
    exact go _ D (Finset.Subset.refl _) dom (Nat.lt_succ_of_le (by simpa using D.card_le_univ))
  intro fuel
  induction fuel with
  | zero => intro E _ _ bad; omega
  | succ fuel ih =>
    intro E smaller closed space
    have roomE := (rank_mono smaller qs k).trans rank
    have rule : RoundValid C qs E (step E) := referenceStep_valid C cert sub ok qs E closed cl ar roomE
    have next (X : State n d) (h : X ⊂ E ∧ DomainsClosed (fun _ => C.apply) X ∧ (Sat qs X ↔ Sat qs E)) :
        referenceLoop step lin fuel X = true ↔ Sat qs E := by
      have lt := Finset.card_lt_card h.1
      exact (ih X (h.1.subset.trans smaller) h.2.1 (by omega)).trans h.2.2
    rw [referenceLoop]
    cases action : step E with
    | answer b => exact (action ▸ rule : RoundValid C qs E (.answer b))
    | reduce X => exact next X (action ▸ rule : RoundValid C qs E (.reduce X))
    | linear =>
      have outcome : ResultValid C qs E (lin E) := valid qs E closed cl ar roomE (action ▸ rule)
      cases last : lin E with
      | inl b => exact (last ▸ outcome : ResultValid C qs E (.inl b))
      | inr X => exact next X (last ▸ outcome : ResultValid C qs E (.inr X))

theorem linear_levels_correct {T : Template S (Fin d)} (C : Catalog d) (cert : C.Valid T)
    (ps : Vector Nat b) (reg : Registered ps d (C.excessArity+2)) (F : ProductFields ps.get)
    (ef : ∀ i, let _ : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩; (F.field i).1.Exact)
    (sufficient : (d+1)^k ≤ r) (height n : Nat) :
    let tables := DomainTables.prepare C k r
    let core := linearResidual (n := n) tables ⟨prepareWeakening C.apply k,b,ps,F,d.log2⟩
    let run := runLevel tables (orderedResidual (prepareTuples d k) r core) height
    ∃ sub, Agrees run sub k r ∧ ChildCorrect sub C.apply k height := by
  let tables := DomainTables.prepare C k r
  let core := linearResidual (n := n) tables ⟨prepareWeakening C.apply k,b,ps,F,d.log2⟩
  let linear := orderedResidual (prepareTuples d k) r core
  change ∃ sub, Agrees (runLevel tables linear height) sub k r ∧ ChildCorrect sub C.apply k height
  induction height with
  | zero =>
    refine ⟨fun qs D => if qs = [] then emptyInput D else false,fun q _ => emptyOr_value q.rows q.dom _,?_⟩
    intro qs D _ _ _ room
    obtain rfl : qs = [] := room.resolve_right (Nat.not_lt_zero _)
    simpa using emptyInput_iff D
  | succ j ih =>
    obtain ⟨sub,agree,correct⟩ := ih
    let child (q : Frame n d) := Prim.call fun _ => runLevel tables linear j q
    let finish := recordedResult core child
    exact ⟨decisionModel C sub finish,solveFrame_recorded_agrees core C child sub agree,
      decisionModel_correct C cert sub correct finish (recordedResult_valid C cert ps reg F ef sufficient child sub agree correct)⟩

theorem prepared_linear_correct {S : Signature} {symbols : Fin t ≃ S.Sym} {T : Template S (Fin d)}
    (B : Book symbols d) (ok : B.Exact T) (C : Catalog d) (cert : C.Valid T)
    (ps : Vector Nat b) (reg : Registered ps d (C.excessArity+2)) (F : ProductFields ps.get)
    (ef : ∀ i, let _ : _root_.Fact (ps.get i+1).Prime := ⟨reg.prime i⟩; (F.field i).1.Exact)
    (xs : Vector (PolyExplicit.Row symbols n) m) :
    let dec := Decoder.ofBook B
    let data : LinearBook d dec.maxArity := ⟨prepareWeakening C.apply dec.maxArity,b,ps,F,d.log2⟩
    ((preparedDecision B C (.linear data (prepareTuples d dec.maxArity))).solve xs).1 = true ↔ Solvable T (PolyExplicit.instanceOf xs) := by
  classical
  let dec := Decoder.ofBook B
  let qs := (dec.compile xs).1
  let D := (board n d (fun _ => Prim.ret true)).1
  let frame : Frame n d := ⟨m,qs,D⟩
  let k := dec.maxArity
  let height := PolyMeter.depth d k
  let R (i : S.Sym) : DecidablePred (T.rel i) := Classical.decPred _
  have same := Decoder.compile_network B ok R xs
  have original := dec.compiled_bounded xs
  have cap : Bounded qs k dec.domainTupleLimit := fun i => ⟨(original i).1,(original i).2.trans (le_max_left ..)⟩
  have ar := stored_arity qs cap
  obtain ⟨sub,agree,correct⟩ := linear_levels_correct C cert ps reg F ef (show (d+1)^k ≤ dec.domainTupleLimit from le_max_right ..) height n
  apply (congrArg (· = true) (agree frame cap)).to_iff.trans
  have full : domainSet D = Finset.univ := fullBoard_set
  have closed : ClosedInput C.apply (network qs) := by
    rw [show network qs = _ from same]; exact compile_closed T R _ _ cert.poly
  have dom : DomainsClosed (fun _ => C.apply) (domainSet D) := by rw [full]; exact fun _ _ _ => Finset.mem_univ _
  apply (correct (network qs) (domainSet D) ar closed dom (Or.inr (fixed_depth_rank _ _ ar))).trans
  rw [full,show network qs = _ from same]
  exact compiled_iff T R _ _ List.mem_finRange

def primeBooks (ps : Vector Nat b) [∀ i, _root_.Fact (ps.get i+1).Prime] : ProductFields ps.get where
  books := Vector.ofFn fun i => ⟨i,fieldBook (ps.get i)⟩
  tag i := congrArg Sigma.fst (get_ofFn _ i)

theorem primeBooks_exact (ps : Vector Nat b) [∀ i, _root_.Fact (ps.get i+1).Prime] (i : Fin b) :
    ((primeBooks ps).field i).1.Exact := by
  let entry (j : Fin b) : (u : Fin b) × FieldBook (ps.get u) := ⟨j,fieldBook (ps.get j)⟩
  have unpack (v : (u : Fin b) × FieldBook (ps.get u)) (e : v = entry i) :
      cast (congrArg (fun j => FieldBook (ps.get j)) (congrArg Sigma.fst e)) v.2 = fieldBook (ps.get i) := by subst v; rfl
  rw [show ((primeBooks ps).field i).1 = _ from unpack _ (get_ofFn entry i)]
  exact fieldBook_exact _

end ZhukCSP.Stored
