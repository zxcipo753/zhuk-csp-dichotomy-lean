import ZhukCSP.Dichotomy
import ZhukCSP.AtomScopeLowerBound
import ZhukCSP.PrimLinearResidual
import ZhukCSP.PrimAffineRows
import ZhukCSP.PrimSearch
import ZhukCSP.HardnessExamples

namespace ZhukCSP.DichotomyExamples

/-- Boolean parity together with both unary pins. -/
def pinnedParity : Template (pinSig oneThreeSig Bool) Bool :=
  withPins (⟨fun _ => parity⟩ : Template oneThreeSig Bool)

theorem parity_hasWNU : HasWNU pinnedParity :=
  .of_idempotent ((pins_poly_iff _ minority).mpr ⟨fun _ => minority_parity, minority_wnu.2.1⟩) minority_wnu

theorem parity_isCore : IsCore pinnedParity := by
  intro f h a b e
  have fixes (v : Bool) : f v = v := h (.inr v) (fun _ => v) rfl
  exact (fixes a).symm.trans (e.trans (fixes b))

theorem parity_decision : HasNPCertificate pinnedParity ∧ HasCatalogDecision pinnedParity := by
  obtain ⟨verify, alt⟩ := csp_dichotomy_ledger pinnedParity
  exact ⟨verify, (alt.resolve_right (fun h => h.1 parity_hasWNU)).2⟩

theorem oneThree_obstruction : ¬ HasWNU oneThreeTemplate := by
  intro h
  obtain ⟨n, w, p, hw⟩ := (hasWNU_iff_idempotent_on_core oneThree_core).mp h
  exact oneThree_noWNU n w p hw

theorem oneThree_reduction : HasNPCertificate oneThreeTemplate ∧
    HasLinearClauseReduction oneThreeTemplate := by
  obtain ⟨verify, alt⟩ := csp_dichotomy_ledger oneThreeTemplate
  exact ⟨verify, (alt.resolve_left (fun h => oneThree_obstruction h.1)).2⟩

/-- On functional scopes the actual catalog ledger cannot dominate all input probes,
even though the same run decides this fixed WNU template correctly. -/
theorem disequality_catalog_cost :
    ∃ K : SolverCatalog AtomScopeLowerBound.signature,
      (∀ {n m} (input : Vector (Atom AtomScopeLowerBound.signature (Fin n)) m),
        ((K.run input).1 = true ↔ Solvable AtomScopeLowerBound.disequality (indexedInstance input.get)) ∧
        (K.run input).2 ≤ K.coefficient * (n + m + 1)^K.degree) ∧
      ¬ AtomScopeLowerBound.CountsScopeProbes (fun input => K.run input) := by
  obtain ⟨K, correct⟩ := finite_template_catalog_decision _ AtomScopeLowerBound.hasWNU
  exact ⟨K, correct, fun probes => AtomScopeLowerBound.no_primitive_bound
    ⟨K.coefficient, K.degree, (fun input => K.run input), probes, correct⟩⟩

local instance : _root_.Fact (Nat.Prime (1+1)) := ⟨Nat.prime_two⟩

def paritySymbols : Fin 3 ≃ (pinSig oneThreeSig Bool).Sym :=
  (@finSumFinEquiv 1 2).symm.trans (finOneEquiv.sumCongr finTwoEquiv)

def parityEquations : StoredGaussian.Equations paritySymbols 1 where
  entries := #v[⟨0, ⟨#v[1,1,1],0⟩⟩, ⟨1,⟨#v[1],0⟩⟩, ⟨2,⟨#v[1],1⟩⟩]
  tag i := by fin_cases i <;> rfl
  equality := ⟨#v[1,1],0⟩

private theorem parity_exact : parityEquations.Exact (numberedTemplate pinnedParity finTwoEquiv.symm) := by
  constructor
  · intro i
    fin_cases i
    · change ∀ x : Fin 3 → Fin 2, (⟨#v[1,1,1],0⟩ : Gaussian.Row (ZMod 2) 3).dot x = 0 ↔
        (finTwoEquiv (x 0) ^^ finTwoEquiv (x 1)) = finTwoEquiv (x 2)
      intro x
      fin_cases x <;> decide
    · change ∀ x : Fin 1 → Fin 2, (⟨#v[1],0⟩ : Gaussian.Row (ZMod 2) 1).dot x = 0 ↔ finTwoEquiv (x 0) = false
      intro x
      fin_cases x <;> decide
    · change ∀ x : Fin 1 → Fin 2, (⟨#v[1],1⟩ : Gaussian.Row (ZMod 2) 1).dot x = 1 ↔ finTwoEquiv (x 0) = true
      intro x
      fin_cases x <;> decide
  · change ∀ x : Fin 2 → Fin 2, (⟨#v[1,1],0⟩ : Gaussian.Row (ZMod 2) 2).dot x = 0 ↔ x 0 = x 1
    intro x
    fin_cases x <;> decide

def parityRun (xs : Vector (PolyExplicit.Row paritySymbols n) m) : Prim Bool :=
  parityEquations.run (StoredGaussian.fieldBook 1) xs

theorem parity_polynomial (xs : Vector (PolyExplicit.Row paritySymbols n) m) :
    ((parityRun xs).1 = true ↔ Solvable pinnedParity (PolyExplicit.instanceOf xs)) ∧
      (parityRun xs).2 ≤ (80+StoredGaussian.width (pinSig oneThreeSig Bool)*10)*(n+m+1)^3 :=
  ⟨(parityEquations.run_spec (StoredGaussian.fieldBook_exact 1) parity_exact xs).trans
      (numbered_solvable pinnedParity finTwoEquiv.symm _),
    parityEquations.run_cost _ xs⟩

/-- Both leading variables are pinned true. The last pin fixes their XOR. -/
def parityRows (last : Bool) : Vector (PolyExplicit.Row paritySymbols 3) 4 :=
  #v[.rel 0 #v[0,1,2], .rel 2 #v[0], .rel 2 #v[1],
    if last then .rel 2 #v[2] else .rel 1 #v[2]]

def oneSymbol : Fin 1 ≃ oneThreeSig.Sym := finOneEquiv

def exactOneBook : Stored.Book oneSymbol 2 :=
  Stored.Book.ofLists (fun _ => [#v[1,0,0], #v[0,1,0], #v[0,0,1]])

private theorem exactOne_book_exact : exactOneBook.Exact (numberedTemplate oneThreeTemplate finTwoEquiv.symm) := by
  intro i v
  change Fin 3 → Fin 2 at v
  rw [exactOneBook, Stored.Book.fetch_ofLists]
  change (∃ w ∈ ([#v[1,0,0],#v[0,1,0],#v[0,0,1]] : List (Vector (Fin 2) 3)), w.get = v) ↔
    (finTwoEquiv (v 0)).toNat + (finTwoEquiv (v 1)).toNat + (finTwoEquiv (v 2)).toNat = 1
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  fin_cases v <;> decide

def oneThreeRows (repeated : Bool) : Vector (PolyExplicit.Row oneSymbol 2) 1 :=
  #v[if repeated then .rel 0 #v[0,0,0] else .rel 0 #v[0,0,1]]

theorem exactOne_search_correct (xs : Vector (PolyExplicit.Row oneSymbol n) m) :
    (exactOneBook.search xs).1 = true ↔ Solvable oneThreeTemplate (PolyExplicit.instanceOf xs) :=
  (exactOneBook.search_spec exactOne_book_exact xs).trans (numbered_solvable _ _ _)

theorem parity_runs :
    let yes := parityRun (parityRows false)
    let no := parityRun (parityRows true)
    (yes.1,yes.2,no.1,no.2) = (true,816,false,729) := by decide

theorem exactOne_runs :
    let yes := exactOneBook.search (oneThreeRows false)
    let no := exactOneBook.search (oneThreeRows true)
    (yes.1,yes.2,no.1,no.2) = (true,254,false,331) := by decide

theorem parity_stored_decision : HasStoredPrimPolynomialDecision paritySymbols pinnedParity := by
  refine ⟨.equations parityEquations (StoredGaussian.fieldBook 1),1+(80+StoredGaussian.width (pinSig oneThreeSig Bool)*10),
    3,fun {n m} xs => ?_⟩
  obtain ⟨answer,cost⟩ := parity_polynomial xs
  refine ⟨answer,?_⟩
  change 1+(parityRun xs).steps ≤ _
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) cost

theorem parity_stored_dichotomy : Stored.HasStoredNPCertificate paritySymbols pinnedParity ∧
    HasStoredPrimPolynomialDecision paritySymbols pinnedParity := by
  obtain ⟨cert,branches⟩ := csp_dichotomy pinnedParity paritySymbols
  exact ⟨cert,(branches.resolve_right (fun h => h.1 parity_hasWNU)).2⟩

theorem oneThree_stored_reduction : Stored.HasStoredNPCertificate oneSymbol oneThreeTemplate ∧
    HasStoredLinearClauseReduction oneSymbol oneThreeTemplate := by
  obtain ⟨cert,branches⟩ := csp_dichotomy oneThreeTemplate oneSymbol
  exact ⟨cert,(branches.resolve_left (fun h => oneThree_obstruction h.1)).2⟩

def signedSymbols : Fin 8 ≃ clauseSig.Sym :=
  (finFunctionFinEquiv (m := 2) (n := 3)).symm.trans (Equiv.piCongrRight fun _ => finTwoEquiv)

def oneClauseCompiler := Stored.freezeCompiler oneSymbol signedSymbols HardnessExample.program HardnessExample.pins

def positiveClause : Vector (PolyExplicit.Row signedSymbols 1) 1 :=
  #v[.rel (signedSymbols.symm (fun _ => false)) #v[0,0,0]]

def clauseCertificate : Vector (Fin 2) (oneClauseCompiler.varCount 1 1) :=
  Vector.ofFn fun i => finTwoEquiv.symm (match (HardnessExample.program.outputNumber HardnessExample.pins 1 1).symm i with
    | .inr b => b
    | .inl (.inl (.inl _)) => true
    | .inl (.inl (.inr (.inr _,k))) => k.val == 1 || k.val == 5 || k.val == 9 || k.val == 10
    | _ => false)

def storedClauseRun : Nat × Nat × Nat × Bool × Bool :=
  let out := oneClauseCompiler.compile positiveClause
  (oneClauseCompiler.varCount 1 1, out.1.size, out.2, (exactOneBook.verify clauseCertificate out.1).1,
    (exactOneBook.verify (Vector.replicate _ 0) out.1).1)

/-- The two signed unit clauses require opposite values of the same variable. -/
def incompatibleClauses : Vector (PolyExplicit.Row signedSymbols 1) 2 :=
  #v[.rel (signedSymbols.symm (fun _ => false)) #v[0,0,0],.rel (signedSymbols.symm (fun _ => true)) #v[0,0,0]]

theorem incompatible_source_unsatisfiable : ¬ Solvable clauseTemplate (PolyExplicit.instanceOf incompatibleClauses) := by
  rintro ⟨s,ok⟩
  have pos := ok (0 : Fin 2)
  have neg := ok (1 : Fin 2)
  change ∃ i : Fin 3, s ((#v[0,0,0] : Vector (Fin 1) 3).get i) ≠ signedSymbols (signedSymbols.symm (fun _ => false)) i at pos
  change ∃ i : Fin 3, s ((#v[0,0,0] : Vector (Fin 1) 3).get i) ≠ signedSymbols (signedSymbols.symm (fun _ => true)) i at neg
  obtain ⟨i,hp⟩ := pos
  obtain ⟨j,hn⟩ := neg
  have simplify (b : Bool) (i : Fin 3) : signedSymbols (signedSymbols.symm (fun _ => b)) i = b :=
    congrFun (show (signedSymbols (signedSymbols.symm (fun _ => b)) : Fin 3 → Bool) = (fun _ => b)
      from signedSymbols.apply_symm_apply _) i
  have bad (b : Bool) (i : Fin 3) (h : s ((#v[0,0,0] : Vector (Fin 1) 3).get i) ≠
      signedSymbols (signedSymbols.symm (fun _ => b)) i) : s 0 ≠ b :=
    fun eqn => h ((congrArg s (Subsingleton.elim _ 0)).trans (eqn.trans (simplify b i).symm))
  have p := bad false i hp
  have n := bad true j hn
  cases e : s 0 with
  | false => exact p e
  | true => exact n e

private def tripleAt (r : PolyExplicit.Row oneSymbol n) : Option (Fin n × Fin n × Fin n) :=
  match r with
  | .eq _ _ => none
  | .rel _ v => some (v.get (0 : Fin 3),v.get (1 : Fin 3),v.get (2 : Fin 3))

private theorem tripleAt_eval (r : PolyExplicit.Row oneSymbol n) (s : Fin n → Bool)
    (e : tripleAt r = some (a,b,c)) (ok : r.atom.eval oneThreeTemplate s) :
    (s a).toNat + (s b).toNat + (s c).toNat = 1 := by
  cases r with
  | eq => contradiction
  | rel i v =>
    simp only [tripleAt,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ok

/-- Row indices and wire addresses of the two incompatible gate blocks. -/
private def conflictGates : List (Fin 27 × (Fin 37 × Fin 37 × Fin 37)) :=
  [(8,12,12,13),(9,17,18,19),(10,0,14,12),(11,0,15,12),(12,0,16,12),
   (13,17,14,20),(14,18,15,21),(15,19,16,22),(17,28,29,30),
   (21,28,0,31),(22,29,0,32),(23,30,0,33)]

set_option maxRecDepth 8192 in
private theorem conflict_layout : conflictGates.all (fun g =>
    tripleAt ((oneClauseCompiler.compile incompatibleClauses).1.get g.1) == some g.2) = true := by decide +kernel

/-- Each gate block must select a true literal. For these two blocks the first
wire would have to encode both Boolean values. -/
theorem incompatible_target_unsatisfiable :
    ¬ Solvable oneThreeTemplate (PolyExplicit.instanceOf (oneClauseCompiler.compile incompatibleClauses).1) := by
  rintro ⟨s,ok⟩
  let x (i : Fin 37) := (s i).toNat
  have eqs : ∀ g ∈ conflictGates, x g.2.1 + x g.2.2.1 + x g.2.2.2 = 1 :=
    fun g hg => tripleAt_eval _ s (beq_iff_eq.mp (List.all_eq_true.mp conflict_layout g hg)) (ok g.1)
  simp [conflictGates] at eqs
  omega

set_option maxRecDepth 8192 in
theorem incompatible_compiler_run :
    let out := oneClauseCompiler.compile incompatibleClauses
    (oneClauseCompiler.varCount 1 2,out.1.size,out.2) = (37,27,1150) := by decide +kernel

def unarySignature : Signature := ⟨Fin 2,fun _ => 1⟩

def unaryBook : Stored.Book (S := unarySignature) (Equiv.refl (Fin 2)) 2 :=
  Stored.Book.ofLists (fun a => [#v[a]])

/-- Ternary addition on the two-element field, with its identity chart on
the full fibre and the trivial chart on each singleton. -/
def unaryCatalog : PolyPreprocess.Catalog 2 where
  excessArity := 1
  operation := Vector.ofFn fun i =>
    let x : Fin 3 → Fin 2 := finFunctionFinEquiv.symm i
    x 0 + x 1 + x 2
  cuts := [(Finset.univ,⟨.affine,{0}⟩)]
  charts := [(Finset.univ,[⟨2,#v[0,1]⟩]),({0},[]),({1},[])]

def unaryProgram : Stored.DecisionProgram (S := unarySignature) (Equiv.refl (Fin 2)) :=
  Stored.preparedDecision unaryBook unaryCatalog
    (.search (Stored.prepareWeakening unaryCatalog.apply (Stored.Decoder.ofBook unaryBook).maxArity))

/-- The self-equality keeps both values available. The two pins in the
second input disagree. Both instances use the recursive stored interpreter. -/
def unaryRun : Bool × Nat × Bool × Nat :=
  let yes := unaryProgram.solve (n := 1) #v[.eq 0 0]
  let no := unaryProgram.solve (n := 1) #v[.rel 0 #v[0], .rel 1 #v[0]]
  (yes.1,yes.2,no.1,no.2)

set_option maxRecDepth 8192 in
theorem stored_clause_runs : storedClauseRun = (26,19,692,true,false) := by decide +kernel

set_option maxRecDepth 8192 in
theorem stored_domain_runs : unaryRun = (true,9369,false,2066) := by decide +kernel

theorem stored_parity_runs :
    let P := Stored.DecisionProgram.equations parityEquations (StoredGaussian.fieldBook 1)
    let yes := P.solve (parityRows false)
    let no := P.solve (parityRows true)
    (yes.1,yes.2,no.1,no.2) = (true,817,false,730) := by decide

/-- Each colour has its two Chinese remainder coordinates. The unary
predicates select odd colours, colours congruent to one modulo three, and even colours. -/
def mixedSignature : Signature := ⟨Fin 3,fun _ => 1⟩

def mixedSymbols : Fin 3 ≃ mixedSignature.Sym := Equiv.refl _

def mixedResidues (sym : Fin 3) (x : Fin 6) : Bool :=
  if sym = 0 then x.val % 2 == 1 else if sym = 1 then x.val % 3 == 1 else x.val % 2 == 0

def mixedTemplate : Template mixedSignature (Fin 6) := ⟨fun sym t => mixedResidues sym (t (0 : Fin 1))⟩

def mixedBook : Stored.Book mixedSymbols 6 :=
  Stored.Book.ofLists fun i => ((List.finRange 6).filter (mixedResidues i)).map (fun a => #v[a])

def mixedModuli : Vector Nat 2 := #v[1,2]

private theorem mixedPrime (i : Fin 2) : Nat.Prime (mixedModuli.get i+1) := by fin_cases i <;> decide

def mixedFields : StoredGaussian.ProductFields mixedModuli.get where
  books := Vector.ofFn (fun i => ⟨i,@StoredGaussian.fieldBook (mixedModuli.get i) ⟨mixedPrime i⟩⟩)
  tag i := congrArg Sigma.fst (Stored.get_ofFn _ i)

def mixedFibre : Stored.LookupTree (Fin 6) (Stored.FibreData 6) :=
  .value ⟨none,[⟨2,#v[0,1,0,1,0,1]⟩,⟨3,#v[0,1,2,0,1,2]⟩]⟩

def mixedInput (consistent : Bool) : Vector (PolyExplicit.Row mixedSymbols 1) 3 :=
  #v[.rel 0 #v[0],.rel 1 #v[0],.rel (if consistent then 0 else 2) #v[0]]

private def oneRow (c : Stored.Constraint n d) (D : Stored.Board n d Bool) : Prim (Stored.Frame n d) := do
  let a ← Prim.emptyVec _
  let rows ← Prim.push a c
  return ⟨1,rows,D⟩

/-- Recover the first two independent pins, one in each characteristic.
Test the original three rows at the reconstructed point of the final slice. -/
def mixedRun (xs : Vector (PolyExplicit.Row mixedSymbols 1) 3) : Prim Bool := do
  let rows ← (Stored.Decoder.ofBook mixedBook).compile xs
  let D ← Stored.board 1 6 (fun _ => Prim.ret true)
  let C ← Stored.mixedChart mixedModuli mixedFibre D
  let worker (q : Stored.Frame 1 6) := Stored.isLive q.rows q.dom
  let z ← Stored.zeroProduct mixedModuli C.widths
  let first ← Prim.read rows 0
  let f ← oneRow first D
  let firstCut ← C.linkedCut mixedFields .initial worker f z
  let _ ← Prim.tag
  match firstCut with
  | none => return false
  | some a =>
    let next ← Stored.zeroProduct mixedModuli a.widths
    let second ← Prim.read rows 1
    let g ← oneRow second D
    let h := StoredGaussian.CutHistory.extend .initial a
    let secondCut ← C.linkedCut mixedFields h worker g next
    let _ ← Prim.tag
    match secondCut with
    | none => return false
    | some c =>
      let last ← Stored.zeroProduct mixedModuli c.widths
      C.test mixedFields (h.extend c) worker ⟨3,rows,D⟩ last

theorem mixed_yes_solvable : Solvable mixedTemplate (PolyExplicit.instanceOf (mixedInput true)) := by
  refine ⟨fun _ => 1,?_⟩
  intro i; fin_cases i <;> rfl

theorem mixed_no_unsatisfiable : ¬ Solvable mixedTemplate (PolyExplicit.instanceOf (mixedInput false)) := by
  rintro ⟨a,h⟩
  have odd := h (0 : Fin 3)
  have even := h (2 : Fin 3)
  change (a 0).val % 2 == 1 at odd
  change (a 0).val % 2 == 0 at even
  have one := beq_iff_eq.mp odd
  have zero := beq_iff_eq.mp even
  omega

set_option maxRecDepth 8192 in
theorem mixed_slice_runs :
    let yes := mixedRun (mixedInput true)
    let no := mixedRun (mixedInput false)
    (yes.1,yes.2,no.1,no.2) = (true,2864,false,2815) := by decide +kernel

theorem mixed_slice_correct (b : Bool) :
    (mixedRun (mixedInput b)).1 = true ↔ Solvable mixedTemplate (PolyExplicit.instanceOf (mixedInput b)) := by
  have yes := congrArg (fun z : Bool × Nat × Bool × Nat => z.1) mixed_slice_runs
  have no := congrArg (fun z : Bool × Nat × Bool × Nat => z.2.2.1) mixed_slice_runs
  change (mixedRun (mixedInput true)).1 = true at yes
  change (mixedRun (mixedInput false)).1 = false at no
  cases b with
  | false => rw [no]; simp [mixed_no_unsatisfiable]
  | true => rw [yes]; simp [mixed_yes_solvable]


def binarySignature : Signature := ⟨Fin 2,fun _ => 2⟩
def binarySymbols : Fin 2 ≃ binarySignature.Sym := Equiv.refl _
def binaryRelation (i : Fin 2) (x : Fin 2 → Fin 2) : Prop :=
  if i = 0 then x 0 ≠ x 1 else x 0 = x 1

def binaryTemplate : Template binarySignature (Fin 2) := ⟨binaryRelation⟩

def binaryBook : Stored.Book binarySymbols 2 := Stored.Book.ofLists fun i =>
  if i = 0 then [#v[0,1],#v[1,0]] else [#v[0,0],#v[1,1]]

def binaryInputs (compatible : Bool) : Vector (PolyExplicit.Row binarySymbols 2) 2 :=
  #v[.rel 0 #v[0,1],.rel (if compatible then 0 else 1) #v[0,1]]

def binaryPrime : Vector Nat 1 := #v[1]
def binaryFields : StoredGaussian.ProductFields binaryPrime.get where
  books := #v[⟨0,@StoredGaussian.fieldBook 1 ⟨Nat.prime_two⟩⟩]
  tag i := by fin_cases i; rfl

def binaryLinear : Stored.LinearBook 2 2 :=
  ⟨Stored.prepareWeakening unaryCatalog.apply 2,1,binaryPrime,binaryFields,1⟩

def binaryProgram : Stored.DecisionProgram binarySymbols :=
  Stored.preparedDecision binaryBook unaryCatalog (.linear binaryLinear (Stored.prepareTuples 2 2))

/-- Enter the affine stage on the full board. A proper domain returned
by a regularity test is retried by the same stored interpreter. -/
def binaryResidualRun (xs : Vector (PolyExplicit.Row binarySymbols 2) 2) : Prim Bool := do
  let decoder := Stored.Decoder.ofBook binaryBook
  let rows ← decoder.compile xs
  let D ← Stored.board 2 2 (fun _ => Prim.ret true)
  let tables := Stored.DomainTables.prepare unaryCatalog 2 decoder.domainTupleLimit
  let linear := Stored.linearResidual (n := 2) tables binaryLinear
  let child := Stored.runLevel tables linear 5
  let choice ← linear child ⟨2,rows,D⟩
  let _ ← Prim.tag
  match choice with
  | .inl b => return b
  | .inr E => Prim.call fun _ => child ⟨2,rows,E⟩

theorem binary_yes_solvable : Solvable binaryTemplate (PolyExplicit.instanceOf (binaryInputs true)) := by
  refine ⟨id,?_⟩
  intro i; fin_cases i <;> exact (by decide : (0 : Fin 2) ≠ 1)

theorem binary_no_unsatisfiable : ¬ Solvable binaryTemplate (PolyExplicit.instanceOf (binaryInputs false)) := by
  rintro ⟨s,h⟩
  exact (show s 0 ≠ s 1 from h (0 : Fin 2)) (show s 0 = s 1 from h (1 : Fin 2))

set_option maxRecDepth 8192 in
theorem binary_program_runs :
    let yes := binaryProgram.solve (binaryInputs true)
    let no := binaryProgram.solve (binaryInputs false)
    (yes.1,yes.2,no.1,no.2) = (true,103716,false,39591) := by decide +kernel

set_option maxRecDepth 8192 in
theorem binary_program_correct (b : Bool) :
    (binaryProgram.solve (binaryInputs b)).1 = true ↔ Solvable binaryTemplate (PolyExplicit.instanceOf (binaryInputs b)) := by
  cases b with
  | true => exact ⟨fun _ => binary_yes_solvable,fun _ => congrArg (fun z : Bool × Nat × Bool × Nat => z.1) binary_program_runs⟩
  | false =>
    have h := congrArg (fun z : Bool × Nat × Bool × Nat => z.2.2.1) binary_program_runs
    change (binaryProgram.solve (binaryInputs false)).1 = false at h
    rw [h]; simp [binary_no_unsatisfiable]

open Lean Elab Command in
run_cmd
  let yes := binaryResidualRun (binaryInputs true)
  let no := binaryResidualRun (binaryInputs false)
  unless (yes.1,yes.2,no.1,no.2) == (true,1921487,false,4056933) do
    throwError "The binary affine residual returned an unexpected answer or operation count."

def pinRows (compatible : Bool) : Vector (PolyExplicit.Row (S := unarySignature) (Equiv.refl (Fin 2)) 1) 2 :=
  #v[.rel 1 #v[0],.rel (if compatible then 1 else 0) #v[0]]

def pinTemplate : Template unarySignature (Fin 2) := ⟨fun a t => t ⟨0,Nat.zero_lt_one⟩ = a⟩

private def unaryTuples : Stored.TupleBook 2 1 where
  entries := #v[⟨0,[#v[]]⟩,⟨1,[#v[0],#v[1]]⟩]
  tag i := by fin_cases i <;> rfl

/-- Every subset of the two-element carrier is closed under ternary parity.
A strict unary weakening contains the coherent old values, adds a new
value, and contains only coherent values. -/
private def unaryWeakTree : Stored.WeakTree 2 1 :=
  let words : List (Vector (Fin 2) 1) := [#v[0],#v[1]]
  let candidates := [[#v[0]],[#v[1]],words]
  Stored.LookupTree.prepare (words.map Stored.LocalProbe.old ++ words.map Stored.LocalProbe.coherent) fun bit =>
    candidates.filter fun row =>
      row.all (fun v => bit (.coherent v)) &&
      words.all (fun v => !(bit (.old v) && bit (.coherent v)) || row.contains v) &&
      row.any (fun v => !(bit (.old v)))

private def unaryWeak : Stored.WeakeningBook 2 1 where
  trees := #v[⟨0,Stored.weakTree unaryCatalog.apply 0⟩,⟨1,unaryWeakTree⟩]
  tag i := by fin_cases i <;> rfl

/-- Start at the general linear residual with a failed origin and retry any
proper domain returned by its regularity check. -/
private def pinResidualWith (weak : Stored.WeakeningBook 2 1) (tuples : Stored.TupleBook 2 1)
    (xs : Vector (PolyExplicit.Row (S := unarySignature) (Equiv.refl (Fin 2)) 1) 2) : Prim Bool := do
  let rows ← (Stored.Decoder.ofBook unaryBook).compile xs
  let board ← Stored.board 1 2 (fun _ => Prim.ret true)
  let tables := Stored.DomainTables.prepare unaryCatalog 1 3
  let book : Stored.LinearBook 2 1 := ⟨weak,1,binaryPrime,binaryFields,1⟩
  let method := Stored.ResidualMethod.linear book tuples
  let linear := method.run (n := 1) tables
  let child := Stored.runLevel tables linear 5
  let outcome ← linear child ⟨2,rows,board⟩
  let _ ← Prim.tag
  match outcome with
  | .inl b => return b
  | .inr E => Prim.call fun _ => child ⟨2,rows,E⟩

def pinResidualRun := pinResidualWith unaryWeak unaryTuples

theorem pin_yes_solvable : Solvable pinTemplate (PolyExplicit.instanceOf (pinRows true)) := by
  refine ⟨fun _ => 1,?_⟩
  intro i
  fin_cases i <;> rfl

theorem pin_no_unsatisfiable : ¬ Solvable pinTemplate (PolyExplicit.instanceOf (pinRows false)) := by
  rintro ⟨s,sol⟩
  have one : s 0 = 1 := sol (0 : Fin 2)
  have zero : s 0 = 0 := sol (1 : Fin 2)
  exact (by decide : (1 : Fin 2) ≠ 0) (one.symm.trans zero)


set_option maxRecDepth 8192 in
theorem pin_residual_runs :
    let yes := pinResidualRun (pinRows true)
    let no := pinResidualRun (pinRows false)
    (yes.1,yes.2,no.1,no.2) = (true,16360,false,21633) := by decide +kernel

theorem pin_residual_correct (b : Bool) :
    (pinResidualRun (pinRows b)).1 = true ↔ Solvable pinTemplate (PolyExplicit.instanceOf (pinRows b)) := by
  have yes := congrArg (fun z : Bool × Nat × Bool × Nat => z.1) pin_residual_runs
  have no := congrArg (fun z : Bool × Nat × Bool × Nat => z.2.2.1) pin_residual_runs
  change (pinResidualRun (pinRows true)).1 = true at yes
  change (pinResidualRun (pinRows false)).1 = false at no
  cases b with
  | false => rw [no]; simp [pin_no_unsatisfiable]
  | true => rw [yes]; simp [pin_yes_solvable]

open Lean Elab Command in
run_cmd
  let prepared := pinResidualWith (Stored.prepareWeakening unaryCatalog.apply 1) (Stored.prepareTuples 2 1)
  let yes := prepared (pinRows true)
  let no := prepared (pinRows false)
  unless (yes.1,yes.2,no.1,no.2) == (true,16360,false,21633) do
    throwError "The prepared unary tables returned an unexpected answer or operation count."

end ZhukCSP.DichotomyExamples
