import ZhukCSP.WNUCore
import ZhukCSP.PolySolverBitCost
import ZhukCSP.Hardness
import ZhukCSP.PrimReductionCorrect
import ZhukCSP.PrimDomainResidual

namespace ZhukCSP

/-- The certificate has one carrier index per variable. The verifier counts value comparisons. -/
def HasNPCertificate [Fintype A] (T : Template S A) : Prop :=
  ∃ (L : RelationTables T) (e : Fin (Fintype.card A) ≃ A),
    ∀ {n m} (rows : Vector (Atom S (Fin n)) m),
      (Solvable T (indexedInstance rows.get) ↔ ∃ cert : Vector (Fin (Fintype.card A)) n,
        (@RelationTables.verify _ _ T L _ _ (e.symm.decidableEq) (cert.map e) rows).1 = true) ∧
      ∀ cert : Vector (Fin (Fintype.card A)) n,
        (@RelationTables.verify _ _ T L _ _ (e.symm.decidableEq) (cert.map e) rows).2 ≤
          m * L.comparisonBound

/-- A fixed program on the core emits rows in the original signature. The costs are
the address writes and indexed table operations of the gadget compiler. -/
def HasLinearClauseReduction [Fintype A] (T : Template S A) : Prop :=
  ∃ D : Finset A, IsCore (induced T D) ∧ (∃ r, Hom T (induced T D) r ∧ ∀ x : D, r x = x) ∧
    ∃ (G : GadgetProgram (pinSig S D) clauseSig) (P : PinTable S D),
      G.dim = Fintype.card D ^ 2 ∧
      G.aux = tableAuxBound (Fintype.card D) (3 * G.dim) ∧
      G.width = tableRowBound (pinSig S D) (Fintype.card D) (3 * G.dim) ∧
      G.Defines (withPins (induced T D)) clauseTemplate ∧ P.Exact (induced T D) ∧
      P.facts.size ≤ ∑ s : S.Sym, Fintype.card D ^ S.ar s ∧
      ∀ {n m} (input : Vector (Atom clauseSig (Fin n)) m),
        (Solvable T (indexedInstance (G.compile P input).get) ↔
          Solvable clauseTemplate (indexedInstance input.get)) ∧
        G.variableCount n m = n * G.dim + (n + m) * G.aux + 1 + Fintype.card D ∧
        G.rowCount P n m = (n + m) * G.width + P.facts.size ∧
        GadgetProgram.writeCost (G.compile P input) ≤ G.rowCount P n m * (3 + Finset.univ.sup S.ar) ∧
        (G.measuredCompile P input).1 = G.compile P input ∧
        (G.measuredCompile P input).2 ≤ G.rowCount P n m * (6 + Finset.univ.sup S.ar)

theorem finite_template_np_complete [Fintype A] (T : Template S A) (obstruction : ¬ HasWNU T) :
    HasNPCertificate T ∧ HasLinearClauseReduction T := by
  obtain ⟨D, core, r, hr, fixes⟩ := exists_core_retract T
  have none : NoWNU (induced T D) :=
    fun n w p h => obstruction ((hasWNU_iff_core core hr).mpr ⟨n, w, p, h⟩)
  obtain ⟨G, P, dim, aux, width, defines, pins, facts, correct⟩ := finite_core_hardness _ core none
  refine ⟨finite_csp_np_certificate T, D, core, ⟨r, hr, fixes⟩, G, P,
    dim, aux, width, defines, pins, facts, fun input => ?_⟩
  obtain ⟨sat, varCount, rows, writes, cost⟩ := correct input
  exact ⟨(retract_solvable hr _).trans sat, varCount, rows, writes,
    (G.measured_compile_spec P input).1, cost⟩

/-- The output dimension, row count and bounded-word instruction count of the
stored-row reduction are bounded simultaneously in `n + m + 1` (under the
explicit-variable input convention where all `n` variables and `m` rows are
explicitly represented). The code of the compiler is fixed by the template. -/
def HasStoredClauseReduction {S : Signature} (T : Template S A) (symbols : Fin t ≃ S.Sym)
    (cs : Fin u ≃ clauseSig.Sym) : Prop :=
  ∃ K : Stored.Compiler symbols cs, ∀ {n m} (xs : Vector (PolyExplicit.Row cs n) m),
    (Solvable T (PolyExplicit.instanceOf (K.compile xs).1) ↔
      Solvable clauseTemplate (PolyExplicit.instanceOf xs)) ∧
    K.varCount n m = n*K.dim + (n+m)*K.aux + 1+K.pins ∧
    K.rows n m = (n+m)*K.width+K.factCount ∧
    (K.compile xs).2 ≤ K.coefficient*(n+m+1)

theorem finite_stored_np_complete {S : Signature} [Fintype A] (T : Template S A)
    (symbols : Fin t ≃ S.Sym) (cs : Fin u ≃ clauseSig.Sym) (h : ¬ HasWNU T) :
    Stored.HasStoredNPCertificate symbols T ∧ HasStoredClauseReduction T symbols cs := by
  refine ⟨Stored.finite_stored_np_certificate T symbols, ?_⟩
  obtain ⟨_, _, _, G, P, _, _, _, _, _, _, correct⟩ := (finite_template_np_complete T h).2
  let K := Stored.freezeCompiler symbols cs G P
  refine ⟨K, fun {n m} xs => ⟨?_, rfl, ?_, K.compile_cost xs⟩⟩
  · rw [Stored.frozen_correct, PolyExplicit.instanceOf_indexed xs]
    exact (correct (xs.map PolyExplicit.Row.atom)).1
  · simp only [Stored.Compiler.rows, Nat.add_mul]

/-- The clause compiler works with every numbering of the eight signed clause symbols. -/
def HasStoredLinearClauseReduction {S : Signature} (symbols : Fin t ≃ S.Sym) (T : Template S A) : Prop :=
  ∀ {u} (cs : Fin u ≃ clauseSig.Sym), HasStoredClauseReduction T symbols cs

theorem stored_reduction_of_no_wnu {S : Signature} [Fintype A] (T : Template S A)
    (symbols : Fin t ≃ S.Sym) (h : ¬ HasWNU T) : HasStoredLinearClauseReduction symbols T :=
  fun cs => (finite_stored_np_complete T symbols cs h).2

/-- A decision witness is finite data interpreted by a public `Prim`-counted
program whose step count is bounded by `C * (n + m + 1)^E`.
Encoding qualification: this bound is polynomial in the explicit input length
under the explicit-variable convention (all `n` declared variables and `m`
rows listed explicitly, giving `Θ(n + m)` words / `Θ((n + m) log(n + m + 2))`
bits, where bounded-word `Prim` operations admit polynomial bit-cost
simulation). Under a compact binary header declaring `n = 2^k` isolated
variables, preprocessing to renumber the occurring variables (and handling
empty-carrier feasibility separately when `n > 0`) is needed before invoking
the `n`-entry board allocator. -/
def HasStoredPrimPolynomialDecision {S : Signature} (symbols : Fin t ≃ S.Sym) (T : Template S A) : Prop :=
  ∃ (P : Stored.DecisionProgram symbols) (C E : Nat), ∀ {n m} (rows : Vector (PolyExplicit.Row symbols n) m),
    ((P.solve rows).1 = true ↔ Solvable T (PolyExplicit.instanceOf rows)) ∧
    (P.solve rows).2 ≤ C*(n+m+1)^E

theorem finite_stored_tractable_of_nonlinear {S : Signature} (T : Template S A)
    (symbols : Fin t ≃ S.Sym) {D : Finset A} {r : A → D} (hr : Hom T (induced T D) r) (e : D ≃ Fin d)
    (C : PolyPreprocess.Catalog d) (valid : C.Valid (numberedTemplate (induced T D) e))
    (nl : PolyPreprocess.NonlinearDomains C.apply) : HasStoredPrimPolynomialDecision symbols T := by
  obtain ⟨B,ok⟩ := Stored.exists_book symbols _
  obtain ⟨c,j,bound⟩ := Stored.prepared_nonlinear_polynomial B C
  exact ⟨Stored.preparedDecision B C .nonlinear,c,j,fun xs => ⟨(Stored.prepared_nonlinear_correct B ok C valid nl xs).trans
    ((numbered_solvable _ e _).trans (retract_solvable hr _).symm),bound xs⟩⟩

/-- An affine equation presentation on a retract gives a cubic algorithm on the
original stored inputs. The retraction and the numbering occur only in its proof. -/
theorem finite_stored_affine_tractable {S : Signature} (T : Template S A)
    (symbols : Fin t ≃ S.Sym) [_root_.Fact (p+1).Prime] {D : Finset A} {r : A → D}
    (hr : Hom T (induced T D) r) (e : D ≃ Fin (p+1))
    (E : StoredGaussian.Equations symbols p) (F : StoredGaussian.FieldBook p)
    (ok : F.Exact) (eqs : E.Exact (numberedTemplate (induced T D) e))
    (rows : Vector (PolyExplicit.Row symbols n) m) :
    ((E.run F rows).1 = true ↔ Solvable T (PolyExplicit.instanceOf rows)) ∧
      (E.run F rows).2 ≤ (80+StoredGaussian.width S*10)*(n+m+1)^3 :=
  ⟨(E.run_spec ok eqs rows).trans ((numbered_solvable _ e _).trans (retract_solvable hr _).symm),
    E.run_cost F rows⟩

theorem stored_polynomial_decision_of_equations {S : Signature} (T : Template S A)
    (symbols : Fin t ≃ S.Sym) [_root_.Fact (p+1).Prime] {D : Finset A} {r : A → D}
    (hr : Hom T (induced T D) r) (e : D ≃ Fin (p+1)) (E : StoredGaussian.Equations symbols p)
    (F : StoredGaussian.FieldBook p) (ok : F.Exact) (eqs : E.Exact (numberedTemplate (induced T D) e)) :
    HasStoredPrimPolynomialDecision symbols T := by
  refine ⟨.equations E F,1+(80+StoredGaussian.width S*10),3,fun {n m} xs => ?_⟩
  obtain ⟨answer,cost⟩ := finite_stored_affine_tractable T symbols hr e E F ok eqs xs
  refine ⟨answer,?_⟩
  change 1+(E.run F xs).steps ≤ _
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) cost

theorem stored_affine_agrees_with_decide {S : Signature} {T : Template S (Fin (p+1))}
    (symbols : Fin t ≃ S.Sym) [_root_.Fact (p+1).Prime]
    (E : StoredGaussian.Equations symbols p) {F : StoredGaussian.FieldBook p}
    (ok : F.Exact) (eqs : E.Exact T) (R : ∀ s, DecidablePred (T.rel s))
    (C : PolyPreprocess.Catalog (p+1)) (valid : C.Valid T) (rows : Vector (PolyExplicit.Row symbols n) m) :
    (E.run F rows).1 = PolySolve.decide T R C valid (PolyExplicit.instanceOf rows) (List.finRange m) :=
  Bool.eq_iff_iff.mpr ((E.run_spec ok eqs rows).trans
    (PolySolve.decide_iff T R C valid _ _ (fun i => List.mem_finRange i)).symm)

/-- All data needed by the search routine are fixed before the input arrives. -/
structure SolverCatalog (S : Signature) where
  size : Nat
  template : Template S (Fin size)
  relations : RelationTables template
  cuts : PolyPreprocess.Catalog size
  valid : cuts.Valid template

namespace SolverCatalog

abbrev relation (K : SolverCatalog S) (r : S.Sym) : DecidablePred (K.template.rel r) :=
  fun x => decidable_of_iff (x ∈ K.relations.table r) (K.relations.spec r x)

def run (K : SolverCatalog S) (rows : Vector (Atom S (Fin n)) m) : Bool × Nat :=
  PolySolve.run K.template K.relation K.cuts K.valid (indexedInstance rows.get) (List.finRange m)

def coefficient (K : SolverCatalog S) := PolySolve.bitConstant K.cuts K.template
def degree (K : SolverCatalog S) := PolyMeter.exponent K.size (PolyMeter.signatureArity S)

theorem run_spec (K : SolverCatalog S) (rows : Vector (Atom S (Fin n)) m) :
    ((K.run rows).1 = true ↔ Solvable K.template (indexedInstance rows.get)) ∧
    (K.run rows).2 ≤ K.coefficient * (n + m + 1)^K.degree := by
  refine ⟨PolySolve.decide_iff K.template K.relation K.cuts K.valid
    (indexedInstance rows.get) (List.finRange m) (fun i => List.mem_finRange i), ?_⟩
  have cost := PolySolve.run_bits K.template K.relation K.cuts K.valid
    (indexedInstance rows.get) (List.finRange m)
  change (K.run rows).2 ≤ K.coefficient * (n + (List.finRange m).length + 1)^K.degree at cost
  rw [List.length_finRange] at cost
  exact cost

end SolverCatalog

/-- Earlier catalog-ledger interface (superseded by `HasStoredPrimPolynomialDecision`
in `csp_dichotomy`). The second projection is the internal solver ledger, including
the published block prices. -/
def HasCatalogDecision (T : Template S A) : Prop :=
  ∃ K : SolverCatalog S, ∀ {n m} (rows : Vector (Atom S (Fin n)) m),
    ((K.run rows).1 = true ↔ Solvable T (indexedInstance rows.get)) ∧
    (K.run rows).2 ≤ K.coefficient * (n + m + 1)^K.degree

theorem numbered_idempotent_wnu {T : Template S A} (e : A ≃ Fin d)
    {w : Op A n} (poly : Poly T w) (hw : IsWNU w) :
    ∃ v : Op (Fin d) n, Poly (numberedTemplate T e) v ∧ IsWNU v := by
  refine ⟨fun x => e (w (e.symm ∘ x)), ?_, hw.1, ?_, ?_⟩
  · intro r x hx
    simpa only [numberedTemplate, Function.comp_def, Equiv.symm_apply_apply] using
      poly r (fun i => e.symm ∘ x i) hx
  · intro a
    exact (congrArg e (hw.2.1 (e.symm a))).trans (e.apply_symm_apply a)
  · intro a b i j
    change e (w (e.symm ∘ spike i a b)) = e (w (e.symm ∘ spike j a b))
    rw [map_spike, map_spike, hw.2.2 (e.symm a) (e.symm b) i j]

/-- Earlier catalog-ledger tractability theorem (superseded by `finite_stored_tractable`). -/
theorem finite_template_catalog_decision [Fintype A] (T : Template S A) (h : HasWNU T) :
    HasCatalogDecision T := by
  obtain ⟨D, core, r, hr, _⟩ := exists_core_retract T
  obtain ⟨_, w, p, hw⟩ := (hasWNU_iff_core core hr).mp h
  let e := Fintype.equivFin D
  obtain ⟨_, pv, hv⟩ := numbered_idempotent_wnu e p hw
  let U := numberedTemplate (induced T D) e
  obtain ⟨C, valid⟩ := PolyPreprocess.catalog_for_wnu U pv hv
  let K : SolverCatalog S := ⟨_, U, finiteRelationTables U, C, valid⟩
  refine ⟨K, fun rows => ?_⟩
  obtain ⟨solves, cost⟩ := K.run_spec rows
  exact ⟨solves.trans ((numbered_solvable _ e _).trans (retract_solvable hr _).symm), cost⟩

/-- Earlier search-based correctness theorem using the `.search` residual
(superseded for the dichotomy by the `.linear` program in `finite_stored_tractable`).
Exact for all WNU templates: upon entry to the linear phase it tests the unary pins
after simultaneous weakening, and on a stable domain failure at the quotient origin
leads to assignment search. -/
theorem finite_stored_domain_correct {S : Signature} [Fintype A] (T : Template S A)
    (symbols : Fin t ≃ S.Sym) (h : HasWNU T) :
    ∃ P : Stored.DecisionProgram symbols, ∀ {n m} (xs : Vector (PolyExplicit.Row symbols n) m),
      (P.solve xs).1 = true ↔ Solvable T (PolyExplicit.instanceOf xs) := by
  obtain ⟨D,core,r,hr,_⟩ := exists_core_retract T
  obtain ⟨_,w,p,hw⟩ := (hasWNU_iff_core core hr).mp h
  let e := Fintype.equivFin D
  obtain ⟨_,pv,hv⟩ := numbered_idempotent_wnu e p hw
  let U := numberedTemplate (induced T D) e
  obtain ⟨C,valid⟩ := PolyPreprocess.catalog_for_wnu U pv hv
  obtain ⟨B,ok⟩ := Stored.exists_book symbols U
  exact ⟨Stored.preparedDecision B C (.search (Stored.prepareWeakening C.apply (Stored.Decoder.ofBook B).maxArity)),fun xs =>
    (Stored.prepared_search_correct B ok C valid xs).trans ((numbered_solvable _ e _).trans (retract_solvable hr _).symm)⟩

/-- Earlier catalog-ledger dichotomy statement (superseded by `csp_dichotomy`).
The positive branch bounds the ledger returned by the catalog run rather than
primitive instructions. -/
theorem csp_dichotomy_ledger [Fintype A] (T : Template S A) :
    HasNPCertificate T ∧
      ((HasWNU T ∧ HasCatalogDecision T) ∨ (¬ HasWNU T ∧ HasLinearClauseReduction T)) := by
  refine ⟨finite_csp_np_certificate T, ?_⟩
  by_cases h : HasWNU T
  · exact Or.inl ⟨h, finite_template_catalog_decision T h⟩
  · exact Or.inr ⟨h, (finite_template_np_complete T h).2⟩

/-- Every fixed finite WNU template has an exact, primitive-counted
polynomial decision program on stored symbol and scope vectors. -/
theorem finite_stored_tractable {S : Signature} [Fintype A] (T : Template S A)
    (symbols : Fin t ≃ S.Sym) (wnu : HasWNU T) : HasStoredPrimPolynomialDecision symbols T := by
  obtain ⟨D,core,r,retract,_⟩ := exists_core_retract T
  obtain ⟨_,_,poly,idempotent⟩ := (hasWNU_iff_core core retract).mp wnu
  let e := Fintype.equivFin D
  obtain ⟨_,numbered,preserves⟩ := numbered_idempotent_wnu e poly idempotent
  let U := numberedTemplate (induced T D) e
  obtain ⟨C,valid⟩ := PolyPreprocess.catalog_for_wnu U numbered preserves
  obtain ⟨B,exactB⟩ := Stored.exists_book symbols U
  obtain ⟨b,ps,registered⟩ := Stored.exists_registered (Fintype.card D) (C.excessArity+2)
  let _ (i : Fin b) : _root_.Fact (ps.get i+1).Prime := ⟨registered.prime i⟩
  let F := Stored.primeBooks ps
  obtain ⟨c,j,bound⟩ := Stored.prepared_linear_polynomial B C ps F
  let k := (Stored.Decoder.ofBook B).maxArity
  let data : Stored.LinearBook (Fintype.card D) k := ⟨Stored.prepareWeakening C.apply k,b,ps,F,(Fintype.card D).log2⟩
  refine ⟨Stored.preparedDecision B C (.linear data (Stored.prepareTuples _ k)),c,j,fun xs => ⟨?_,bound xs⟩⟩
  exact (Stored.prepared_linear_correct B exactB C valid ps registered F (Stored.primeBooks_exact ps) xs).trans
    ((numbered_solvable _ e _).trans (retract_solvable retract _).symm)

/-- The finite-domain CSP dichotomy on stored rows under the explicit-variable
convention (`n` declared variables and `m` stored rows, explicit input length
`Θ(n + m)` words). Every template has a linear word-operation stored NP
verifier; either `HasWNU T` and a fixed `.linear` program decides solvability
in `C * (n + m + 1)^E` bounded-word `Prim` operations (admitting polynomial
bit-cost simulation on explicit inputs), or `¬ HasWNU T` and stored signed
3-SAT admits a linear-size, linear word-operation many-one reduction to `T`. -/
theorem csp_dichotomy {S : Signature} [Fintype A] (T : Template S A) (symbols : Fin t ≃ S.Sym) :
    Stored.HasStoredNPCertificate symbols T ∧
      ((HasWNU T ∧ HasStoredPrimPolynomialDecision symbols T) ∨
       (¬ HasWNU T ∧ HasStoredLinearClauseReduction symbols T)) := by
  refine ⟨Stored.finite_stored_np_certificate T symbols,?_⟩
  by_cases wnu : HasWNU T
  · exact Or.inl ⟨wnu,finite_stored_tractable T symbols wnu⟩
  · exact Or.inr ⟨wnu,stored_reduction_of_no_wnu T symbols wnu⟩

end ZhukCSP
