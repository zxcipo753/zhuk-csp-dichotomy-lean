# A Lean blueprint for the finite-domain CSP dichotomy

For every finite template and every numbering of its relation symbols, `ZhukCSP.csp_dichotomy` proves the finite-domain CSP dichotomy on stored rows. Every template has a linear word-operation primitive-time certificate verifier. If the template has a spike-WNU, a fixed deterministic program decides solvability in at most `C * (n + m + 1)^E` bounded-word primitive operations for every vector of `m` rows on `n` variables. Without a spike-WNU, stored signed 3-SAT admits a linear-size, linear word-operation many-one reduction to the template. **Encoding qualification:** the parameter `n + m + 1` matches encoded input size under the standard explicit-variable CSP convention (all `n` declared variables and `m` constraint rows represented explicitly, giving `Θ(n + m)` words and polynomial bit-cost simulation in the bounded-word `Prim` model; the linear verifier and reduction bounds are word-operation bounds rather than exact logarithmic-overhead bit-cost bounds). Because the stored driver allocates an `n`-entry domain board upfront (even when `m = 0`), a compact binary header declaring `n = 2^k` isolated variables would require first renumbering occurring variables and checking empty-carrier feasibility separately. [Dichotomy and tractability theorems](ZhukCSP/Dichotomy.lean) · [Stored decision programs](ZhukCSP/PrimDomainResidual.lean)

The mathematical reference for Phases 1–8 is Dmitriy Zhuk, “A Proof of the CSP Dichotomy Conjecture,” *Journal of the ACM* **67**(5), article 30, 1–78 (2020). Phases 9–12 follow the numbering in *A simplified proof of the CSP Dichotomy Conjecture and XY-symmetric operations*, version 2 (2024). The algebraic hardness argument predates the tractability proof. [Journal article](https://doi.org/10.1145/3402029) · [2020 author manuscript](https://arxiv.org/pdf/1704.01914) · [2024 author manuscript](https://arxiv.org/abs/2404.01080v2) · [Bulatov, Jeavons and Krokhin](https://doi.org/10.1137/S0097539700376676)

## Results in the assembled package

| Statement | Scope |
|---|---|
| `finite_stored_tractable`, `csp_dichotomy` | With a spike-WNU, the same fixed stored `.linear` program returns true exactly on solvable instances and satisfies the bounded-word primitive polynomial bound `C * (n + m + 1)^E` for every `n, m` (polynomial in explicit input length under the explicit-variable convention). The full theorem includes the linear word-operation certificate verifier for every template and the linear-size, linear word-operation many-one reduction from stored signed 3-SAT in the complementary case. The earlier catalog-ledger statement remains available as `csp_dichotomy_ledger`, and the earlier `.search`-fallback correctness theorem remains available as `finite_stored_domain_correct`. [Statements and proofs](ZhukCSP/Dichotomy.lean) |
| `hasWNU_iff_core`, `hasWNU_iff_exists_core` | Spike identities on the original template are equivalent to an idempotent WNU on each core admitting a homomorphism from the template. The diagonal endomorphism of the core is a permutation. A power of it is its inverse, and composing this power with the operation fixes every diagonal value. The proofs include the empty carrier. [Core equivalence](ZhukCSP/WNUCore.lean) |
| `nonlinearSafeRestriction`, `linearWeakeningLaw` | Both restriction laws hold for every operation on every numbered finite carrier. Each cut premise supplies special WNU where needed. A geometric center is a catalog candidate ahead of every PC cut. Surjectivity and inverse images of centers and binary absorbers give `BACFree` on the selected quotient, the hypothesis for a PC root step of Theorem 43. The package's `SFree` excludes only simultaneous binary absorption and centrality. [Catalog](ZhukCSP/PolyCatalogCuts.lean) · [Factor proof](ZhukCSP/PolynomialCutFactors.lean) · [Restriction laws](ZhukCSP/M5RestrictionBridge.lean) |
| `finite_template_catalog_decision` | A fixed catalog for the numbered core supplies a single solver for every input size. Retraction preserves solutions, and normalization supplies a special WNU. The coefficient and exponent in the bound on `SolverCatalog.run` depend only on this fixed data. [Solver](ZhukCSP/Dichotomy.lean) · [Ledger bound](ZhukCSP/PolySolverBitCost.lean) |
| `finite_template_np_complete` | The obstruction is precisely `¬ HasWNU T`. The certificate has `n` carrier indices, with at most `m * L.comparisonBound` value comparisons. The compiler emits `n * G.dim + (n + m) * G.aux + 1 + card D` variable slots and `(n + m) * G.width + P.facts.size` rows. Its measured output equals the reduction, with at most six plus the maximum relation arity in indexed charges per output row. These units count whole variable addresses. [Compiler and certificates](ZhukCSP/Hardness.lean) · [Counters](ZhukCSP/HardnessCosts.lean) |
| `finite_stored_np_certificate`, `finite_stored_np_complete` | A row stores its numeric symbol and scope vector. A certificate gives one carrier index per variable. Including the row-vector header and loop tests, the verifier takes at most `2 + m * (B.rowBound + 6)` bounded-word operations. For any numbering of the source and target symbols, `K.compile` emits the target vector in at most `K.coefficient * (n + m + 1)` bounded-word operations. Its variable and row counts are respectively `n*K.dim + (n+m)*K.aux + 1 + K.pins` and `(n+m)*K.width + K.factCount`. [Verifier](ZhukCSP/PrimVerifier.lean) · [Compiler](ZhukCSP/PrimReduction.lean) · [Agreement with the mathematical reduction](ZhukCSP/PrimReductionCorrect.lean) |
| `finite_stored_domain_correct` | Earlier search-based correctness theorem (superseded for the dichotomy by the `.linear` program in `finite_stored_tractable`). For any symbol numbering and every template with a spike-WNU, a fixed `.search` program accepts a stored row vector if and only if its instance has a solution, covering every variable and row count including zero. [Input decoding](ZhukCSP/PrimDomainInput.lean) · [Stored interpreter](ZhukCSP/PrimDomainResidual.lean) |
| `linearResidual_polynomial`, `prepared_linear_polynomial` | For a fixed catalog, registered fields and weakening table, the recursive linear program on stored input rows uses at most `C * (n + m + 1)^E` primitive operations, including decoding, constructing weakened networks, probing masked components, recovering equations and applying earlier cuts. [Residual cost](ZhukCSP/PrimLinearResidual.lean) · [Whole-program bound](ZhukCSP/PrimDomainResidual.lean) |
| `LinearFrame.critical`, `LinearFrame.round_valid`, `linearResidual_valid` | The chosen frontier satisfies the weakening law on the current Gaussian slice. Linked and nonlinked branches either decide, return a strict solution-preserving domain restriction, or learn an equation containing every feasible point and excluding the failed probe. The last outcome strictly decreases total parameter dimension. [Product slices and component equations](ZhukCSP/PrimProductSlice.lean) · [Stored round and its induction](ZhukCSP/PrimLinearResidual.lean) |
| `finite_stored_tractable_of_nonlinear` | If the catalog on a numbered retract is valid and each nonsingleton closed domain admits a nonlinear cut, there exist fixed constants `C,E` bounding every run by `C * (n + m + 1)^E`. The proof includes the recursive calls on projected networks. [Recursion bound](ZhukCSP/PrimDomainBudget.lean) · [Transfer to the original template](ZhukCSP/Dichotomy.lean) |
| `finite_stored_affine_tractable` | If a retract has a presentation with one equation per relation symbol over a prime field, dense Gaussian elimination decides instances of the original template in at most `(80 + 10 * width S) * (n + m + 1)^3` operations. Repeated variables contribute to the same coefficient. [Stored equations](ZhukCSP/PrimAffineRows.lean) · [Transfer to the original template](ZhukCSP/Dichotomy.lean) |
| `AtomScopeLowerBound.no_primitive_bound` | One stored relational atom for Boolean disequality on two variables can compute its second scope coordinate from the parity of arbitrarily many bits. A yes-instance on all-zero bits becomes a no-instance when any single bit changes. Every correct adaptive bit reader must inspect them all on that run. This contradicts any bound `C * 4^E` counting those probes. Boolean majority preserves the template. [Kernel proof](ZhukCSP/AtomScopeLowerBound.lean) |

### Input representation and execution cost

A vector of `Atom` values stores the outer row constructors. A relational row's scope is still a function from column positions to variables. Relation symbols can also carry functions, as the eight signed-clause patterns do in `clauseSig`. The lower bound already holds with a single unit symbol. `PolyExplicit.Row` stores a numeric symbol identifier and a vector of variable addresses. Every semantic atom has such a representative. Its decoded instance is exactly the one accepted by the certificate and reduction interface. The earlier catalog ledger starts after decoding. The stored interpreter counts decoding as part of its execution. For raw atom inputs, `disequality_catalog_cost` applies the lower bound directly to the assembled solver. [Atom definition](ZhukCSP/Basic.lean) · [Signed-clause signature](ZhukCSP/BooleanGadgets.lean) · [Stored rows](ZhukCSP/PolyExplicitInput.lean) · [Catalog cost example](ZhukCSP/DichotomyExamples.lean)

The primitive evaluator counts bounded-word instructions. For example, the verifier follows a stored scope index to a certificate entry and compares it with the corresponding stored relation-tuple entry. Its bound covers failed comparisons and short-circuit exits. The gadget compiler counts numeric address arithmetic and the pushes that materialize its output. These costs use unit-cost bounded addresses and vector access; accordingly, the linear verifier and reduction bounds are word-operation bounds, and on explicit instances (`n` declared variables and `m` rows listed explicitly) addresses have `O(log(n + m + 2))` bits and the inspected operations admit polynomial bit-cost simulation (without claiming an exact logarithmic bit-cost factor for multiplication, memory simulation, or vector copies). Under a compact binary header declaring `n = 2^k` isolated variables, renumbering the occurring variables and checking empty-carrier feasibility separately is required before invoking the `n`-entry board allocator. The bounds apply to those particular programs. [Instructions and control flow](ZhukCSP/PrimTime.lean) · [Array construction](ZhukCSP/PrimVector.lean) · [Certificate check](ZhukCSP/PrimVerifier.lean) · [Gadget code](ZhukCSP/PrimGadget.lean)

The consistency pass constructs the binary support matrix from the decoded constraints, repeatedly tightens it through each intermediate variable, and removes failed diagonal entries. The graph pass finds value components by a level-by-level flood. The projection pass materializes each selected scope, its supported tuples and its pinned child domain. Lean proves agreement with the mathematical passes and polynomial bounds on their work. For passes that invoke children, the bounds include the counters returned by those children. [Cycle closure](ZhukCSP/PrimCycleInput.lean) · [Component search](ZhukCSP/PrimGraph.lean) · [CheckTuple and component pins](ZhukCSP/PrimComponents.lean) · [Irreducibility projections](ZhukCSP/PrimProjection.lean)

Fixed-template decision trees store cut masks, quotient charts and all strict weakenings for each local arity. Given the fixed operation, an executable finite enumeration constructs the weakening tables. The interpreter selects a leaf using table-membership and coherence probes. It packs the weakened rows into a physical vector and reuses it across all unary pins. A child can therefore have a different row count from its parent. The number of weakened rows is at most the parent count times a fixed template constant. The cost proof evaluates each child bound at its new row count. [Template data](ZhukCSP/PrimCatalog.lean) · [Stored weakened networks](ZhukCSP/PrimWeakFrames.lean) · [Pin tests and bounds](ZhukCSP/PrimLinearRegular.lean)

On pinned parity, the public decision program takes 817 primitive operations on the accepting example and 730 on the rejecting example. The recursive interpreter takes 9,369 on a self-equality and 2,066 on conflicting unary pins. For the hard template, translating the single clause with three copies of the positive literal produces 26 variables and 19 rows in 692 operations. The stored verifier accepts the supplied witness and rejects the all-zero certificate. Translating the two opposing unit clauses produces 37 variables and 27 rows in 1,150 operations. The kernel checks the emitted wire addresses, and the exact-one equations on those wires rule out every target assignment. [Examples](ZhukCSP/DichotomyExamples.lean)

The domain loop strictly reduces the board when it retries a network. Its child calls descend a fixed-template rank. The linear residual checks the quotient origin, constructs a pool of strict weakenings tagged by original row occurrence, tests selected frontiers and learns equations in a product of prime fields. The initial parameter dimension is at most `n * d.log2` for the numbered core of size `d`. Each learned equation removes a free parameter, so at most `n * d.log2 + 1` rounds are needed. The bound includes each child invocation, component search, reconstruction of a basis, and evaluation after earlier cuts. [Domain recursion](ZhukCSP/PrimDomainLevel.lean) · [Stored Gaussian families](ZhukCSP/PrimGaussianFamily.lean) · [Stored mixed-prime rounds](ZhukCSP/PrimLinearResidual.lean) · [Program bounds](ZhukCSP/PrimDomainResidual.lean)

On two variables, the general linear program accepts repeated parity disequalities in 103,716 primitive operations and rejects a disequality conjoined with equality in 39,591. Direct calls to the linear residual on agreeing and conflicting unary pins take 16,360 and 21,633 operations. The kernel checks the counts and solvability in all four cases. A mixed mod-2/mod-3 example checks two successive cuts and reaches the correct answers in 2,864 and 2,815 steps. A compiled regression enters the linear residual on the two parity instances with its counted recursive child and checks the answers in 1,921,487 and 4,056,933 steps. [Stored examples](ZhukCSP/DichotomyExamples.lean)

`Crucial.frontier_perm` identifies the stored frontier with the mathematical one, including repeated occurrences of a row. `Crucial.single_coverage` proves the single-row weakening premise used by the linked branch. Masked component queries and quotient pins call the solver at a strictly lower rank. Together these facts give `linearResidual_valid`. The interpreter puts tuple vectors in a canonical order before the residual runs. Theorems `prepared_linear_correct` and `prepared_linear_polynomial` therefore apply to the same executable decision program. Its fixed tables provide the numerical witness in `finite_stored_tractable`. It uses the linear residual throughout the recursion. [Frontier and child-rank proofs](ZhukCSP/PrimLinearResidual.lean) · [Program correctness and cost](ZhukCSP/PrimDomainResidual.lean) · [Transfer from the core](ZhukCSP/Dichotomy.lean)

### Unified kernel audit

Lean 4.35.0 compiled 725 library modules and the umbrella serially with warnings promoted to errors. The library and umbrella contain 61,414 Lean lines and 3,132 named source theorems and lemmas. The audit obtained 8,951 axiom reports, including all 6,615 public theorem constants. The axiom union was `{propext, Classical.choice, Quot.sound}`. Full serial `python3 build.py --audit` and incremental post-docstring re-audit both passed with zero errors, warnings and forbidden tokens. [Audit declarations](Audit.lean) · [Build script](build.py)

An independent replay with `lean4export` 3.1.0 and single-threaded `nanoda_bin` 0.4.19 checked 43,428 declarations with zero errors. All 7,269 public and private theorem constants in the package were named export roots, including both stored dichotomy theorems, Theorems 41–44, the restriction laws, all 282 example theorem constants and the four literature counterexamples below. Export took 23.07 seconds and kernel checking took 33.41 seconds. A traversal of the erased code for the decision program, verifier and reduction resolved all 1,566 reachable functions and found zero classical operations or catalog-ledger calls. The linear interpreter and its recursive driver reach 1,314 functions, with zero assignment-search calls. [Independent transcript and complete export root list](verification/final-dichotomy-kernel.log)

### Four checked examples relevant to the literature

| Source | Counterexample and scope of the repair |
|---|---|
| Zhuk 2020, the domain-size induction around Theorem 9.9 | In the affine plane over the two-element field, a private projection retains the plane and introduces a proper line. The rank counting distinct nonsingleton domain shapes increases. Restricted replacement lemmas carry additional rank hypotheses. The assembled structural proof uses the 2024 induction on domain mass. [Rank witness](ZhukCSP/PrivateAffineProjection.lean) · [Replacement bounds](ZhukCSP/NonsingletonRankBudget.lean) · [Domain mass](ZhukCSP/WeakeningMeasure.lean) · [2020 manuscript](https://arxiv.org/abs/1704.01914v11) |
| Zhuk 2024, Lemma 19 | Two Boolean pins with independent binary absorption terms can project to a singleton admitting no common binary absorbing term. A common witness gives binary absorption of the projection. Ordinary absorption suffices in the application with independent witnesses. [Example](ZhukCSP/BinaryProjectionExample.lean) · [Projection lemmas](ZhukCSP/CentralBoxes.lean) · [Section 2.3](https://arxiv.org/html/2404.01080v2#S2.SS3) |
| Zhuk 2024, Lemma 34(p) | A single row consisting of two independent equality pairs is connected and linked but lacks the proposed prime incidence label. The needed internal bridges follow for essential critical rows from their coordinate repairs. [Example](ZhukCSP/ConnectedRowExample.lean) · [Crucial-row proof](ZhukCSP/CriticalRowBridges.lean) · [Section 3.2](https://arxiv.org/html/2404.01080v2#S3.SS2) |
| Zhuk 2024, Lemmas 84 and 86(3) | A symmetric bridge on the field of three elements relates opposite differences. It omits a tuple present in every single-chart equal-difference relation. Composing with its converse gives the equal-difference relation, and an additive isomorphism accounts for the change of chart in the general affine statement. [Example and square](ZhukCSP/ReversedDifferenceBridge.lean) · [Affine classification](ZhukCSP/AffineBridgeDifferences.lean) · [Section 5.4](https://arxiv.org/html/2404.01080v2#S5.SS4) |

## Development history

The following milestone notes and counts describe their respective source snapshots. The results above describe the assembled package.

## M1. Normalize the language

Model relation symbols with fixed arities, constraints with ordered scopes, and equality as a logical atom. A pp formula has finitely many private witnesses and a finite conjunction, including the empty conjunction. The interpretation compiler uses one coordinate block per variable, adds a domain constraint even for an isolated variable, and translates equality through the kernel of the coordinate map. Disjoint witness indices make independently chosen witnesses compatible on precisely the shared coordinates.

Minimize the cardinality of a homomorphic image inside the original template. An endomorphism missing a value contradicts minimality. Invert the restriction on the resulting core to obtain a retraction. To remove pins, attach one copy of the positive diagram; any solution acts on that copy by a core automorphism. For fixed $T$, the copy contributes a constant number of variables and facts. Tensor powers of a WNU give a special WNU after a common positive idempotent iterate of its one-exception maps. The arity may grow with the template.

## M2. Algebra and local consistency

Use syntactic terms over one shared signature for both factors of a product. This permits the same term to act on the two coordinates. State absorption relative to an ambient subuniverse, recording arity and closure. Nontriviality means nonempty and proper. Intersections may be empty. A center uses a subdirect compatible relation to a finite algebra with a special WNU of the same arity and with no proper nonempty binary absorber. Its elements are exactly those with full fibers. The files also distinguish ternary absorption and PC subuniverses.

For a proper linked subdirect relation on finite idempotent algebras in a Taylor variety, derive a proper absorber in a factor. The proof constructs a term with surjective slices, extends a maximal common-neighbor set, and descends through repeated shared-neighbor relations. Boolean majority and NAND give a proper linked example in which both factors lack proper binary absorbers. [Barto–Kozik, Theorems 2.3 and 2.11](https://www1.karlin.mff.cuni.cz/~barto/Articles/lmcs_arXive.pdf)

Generalized arc consistency removes each value lacking a coherent supporting tuple in some incident constraint. Compare its output with all 1-consistent restrictions and with the original set of assignments. For cycle consistency, every closed constraint walk must lift with equal prescribed endpoints for every retained value. Irreducibility quantifies over projected subinstances. Each must be fragmented, linked, or have a subdirect solution set. The pair closure now supplies the cycle-consistency conclusion in Lemma 5.3. The solver checks nullary tables for feasibility. The effective irreducibility test in 5.4 remains open. [Cycle closure](ZhukCSP/CycleClosure.lean)

## M3. Classify domains

Handle the singleton directly. For a larger finite algebra $(A,w)$ with a special $m$-ary WNU, Theorem 5.1 gives a proper nonempty binary absorber, a proper nonempty center, a non-universal congruence with polynomially complete quotient, or a non-universal congruence with quotient isomorphic to the **$m$-ary sum** on a prime field. Idempotence of that sum implies that $p$ divides $m-1$. Equality is an eligible congruence. A fixed WNU reduct is essential when transferring structure to the algorithm.

The checked proof takes a maximal proper congruence and classifies its simple quotient directly. A compatible subdirect relation with a simple left coordinate either has singleton fibers or fills the product under the binary-absorption and center exclusions. Apply this to tables of polynomial operations with parameters. Constants put the diagonal in the table relation, and variable projections separate distinct inputs. A missing polynomial table has a minimal obstructing set of coordinates. Fixing all but three produces a compatible Latin relation. Its quasigroup is isotopic to a compatible loop, and the special WNU identity makes the loop operation medial. The resulting Abelian group gives the prime-sum alternative. This proof of 5.1 avoids a separate formalization of Rosenberg’s classification. The PC subuniverses used by the algorithm may involve intersections of classes from several eligible congruences. [FourTypes](ZhukCSP/FourTypes.lean) · [Zhuk, Theorem 5.1](https://arxiv.org/pdf/1704.01914)

## M4. Justify the restrictions

The 2020 proof obtains the nonlinear restrictions from Theorem 9.7. The current development follows the 2024 proof through Theorems 41–44. It reuses expanded covering maps, linked congruences and crucial weakenings. For a dividing congruence with surviving classes, each weakened row supplies a class witness. The checked proof recovers its incidence from the synchronized cover or from one selected member of the family. The three applications below use the 2020 numbering. [Structural induction](ZhukCSP/StructuralCoverInduction.lean) · [Surviving classes](ZhukCSP/FreeParentCoverStep.lean) · [Zhuk, §§3.3–3.4](https://arxiv.org/html/2404.01080v2#S3.SS3)

* **Binary and central.** In a cycle-consistent irreducible instance, restriction of one domain to the specified nontrivial absorber or center preserves existence of a solution. Individual assignments can disappear.
* **PC.** For a 2024 PC step the quotient image at the current parent has no proper binary absorber or geometric center. Every class of the prescribed factor preserves feasibility. The 2020 driver tests centers defined by full rows of a subdirect binary relation. That test leads to the additional integration case below.
* **Linear.** Use the least linear congruence on each domain. Project constraint tables to products of prime-field factors, express each projection by equations, and maintain a parameter space containing all liftable solutions. The staged 5.7 interface supplies linkedness, cycle consistency, irreducibility, both freeness conditions, subdirect solutions after simultaneous weakening, minimal linear quotients, a parameter map and liftability after each single-constraint weakening. The checked scalar-pin proof also works without a linkedness test on the original or projected instance. It gives an empty, full or single-prime-equation set of liftable parameters.

For one prime field, the checked compiler reconstructs equations from invariant tables. The executable branch checks saturation before lifting a quotient assignment. For the general parameter classification, the expanded-cover argument transfers a prime label to an original row. The scalar pin argument also gives the classification after deletion of dummy columns, including instances whose essential projection loses linkedness. [Parameter theorem](ZhukCSP/Theorem44.lean) · [Raw scalar formulation](ZhukCSP/ListScalarCharts.lean) · [Zhuk, Theorem 44](https://arxiv.org/html/2404.01080v2#S3.SS4)

## M5. Prove the algorithm and its cost

The current executable loop has verified cycle pruning, Gaussian and finite-search branches. Zhuk’s polynomial recursion still needs constructive irreducibility checking, nonlinked decomposition and constraint weakening. The single-prime axis routine extracts an equation from a membership test and an excluded parameter. Implementing that test with the required recursive cost remains part of the affine branch.

Choose an explicit finite encoding with enumerated vertices and tagged constraint rows. Quotient logical equalities by variable identification. Bound input and intermediate bit lengths, finite-table lookup, field operations, all loops, and the number and sizes of recursive children. Lemma 5.2 bounds call depth in terms of the fixed domain and its bounded-arity language of invariant relations. The main domain loop decreases total domain size. The affine loop decreases dimension, and weakening calls decrease the finite relation order. Combine the depth bound with polynomial branching and per-node costs. The encoding and cost model must also cover the preprocessing and hardness maps.

## M6. Extract hardness

Work on the core with singleton predicates. For finite idempotent algebras supply the Taylor/WNU equivalence and the projection-algebra obstruction in the generated variety. Obtain a finite power, a subalgebra and a quotient realizing two projection-only values. Use finite polymorphism–invariant duality with equality to give pp definitions of the interpretation domain, its equality kernel, and the required Boolean relations. Connect the polymorphism algebra, which need not have a finite generating signature, to this argument explicitly. Compose the resulting interpretation with the proved exact-one clause gadget, remove pins, and use the core retraction. Prove the reduction bound in the M5 encoding and verify a guessed CSP assignment in polynomial time. [Algebraic hardness theorem](https://doi.org/10.1137/S0097539700376676)

## Phase 2 results

The finite core and WNU normalization from M1 supply the input to the single-special-WNU classification. In M3 the verified reduction takes a maximal proper congruence and lifts each of the four possible outcomes. For a preserved affine parallelogram, the special identity gives the ordinary sum, and a maximal additive subgroup gives a prime-order quotient. For every Boolean special WNU, monotonicity gives the order case. A nonmonotone operation yields negation with parameters. An odd binary minor then gives polynomial completeness, while even binary minors give additive weights on disjoint supports and hence parity. Phase 3 extends that classification to every finite carrier.

The affine algorithm uses one prime field throughout an instance. For an idempotent sum of arity at least two, invariant relations are exactly heap-closed relations. Boolean majority gives a concrete WNU that fails to preserve parity. On a prime field, a WNU preserving the affine parallelogram preserves every affine equation. The compiler enumerates candidate coefficient vectors and right-hand sides in a fixed order, including for an empty table. It produces at most $p^{k+1}$ equations per constraint of arity at most $k$. It adds coefficients when two columns name the same variable. For $r$ equations and $n$ unknowns, the metered solver returns exactly the unmetered result and charges at most $4(r+1)(n+1)^2$ field operations and zero tests. For $q$ input tables the compiled bound uses $r \leq q p^{k+1}$. The enumeration cost depends on the field and maximum relation arity, which are fixed for a fixed template. The measured bound covers elimination and back substitution. The full bit-cost proof for Zhuk's recursion belongs to M5.

The M4 restriction contracts specify the source of completeness. In a nonfragmented, nonlinked irreducible instance, each value occurs in a solution. In the binary absorbing box theorem, each selected coordinate is hit by a relation tuple and one binary absorption term works on the factors. On a simple cycle, cycle consistency extends the chosen root value. In the PC-only result, all domains are full copies of a common finite carrier, the operations may vary, every domain is PC and free of proper nonempty binary absorbers and centers, and every valid table is compatible. The subdirect decomposition and cycle consistency then permit arbitrary repinning. All statements have been proved under these hypotheses. The general Theorems 5.5–5.7 remain open. [Zhuk, Sections 5, 7 and 9](https://arxiv.org/pdf/1704.01914)

Each row lists the theorem declarations in its module, including private proof lemmas. The audit prints the kernel dependencies for each declaration. LOC counts include blank lines and comments.

| Module | LOC | Proved results | Lean declarations |
|---|---:|---|---|
| [Affine](ZhukCSP/Affine.lean) | 206 | Cosets, heap congruences, affine WNU coefficients, heap minors, and absence of proper absorbers in a prime sum algebra. | `heap_coset_iff`, `prime_module_coset`, `heap_hom_of_preserves`, `affine_wnu_coefficients`, `special_affine_is_sum`, `heap_congruence_subgroup`, `majority_fails_affine_parity`, `weighted_preserves_equation`, `affine_wnu_preserves_equations`, `sum_term_coefficients`, `prime_sum_absorber_full`, `sum_heap_minor`, `sum_invariant_iff_heap` |
| [Gaussian](ZhukCSP/Gaussian.lean) | 210 | Fraction-free elimination, back substitution, exact decision, solution cosets and measured field operations. | `get_ofFn`, `dot_cons`, `eliminate_dot`, `eliminate_iff`, `tail_iff`, `extend_solution`, `solve_spec`, `solve_isSome_iff`, `solution_coset`, `measuredFind_spec`, `measuredSolve_result`, `measuredSolve_bound` |
| [AffineTables](ZhukCSP/AffineTables.lean) | 90 | Executable enumeration of defining equations over a prime field, justified by dual separation. Examples include a free column and inconsistent systems. | `dot_functionalRow`, `mem_residues`, `mem_vectors`, `tableEquations_spec`, `gaussian_examples` |
| [AffineCSP](ZhukCSP/AffineCSP.lean) | 98 | Compilation of scoped tables to dense equations, repeated columns, fixed-arity row bounds and lifting for saturated quotient constraints. | `scatter_dot`, `compileTables_iff`, `affineCSP_decision`, `saturated_affine_lift`, `flatMap_bound`, `vectors_bound`, `tableEquations_bound`, `affineCSP_field_bound`, `sumCSP_decision` |
| [Central](ZhukCSP/Central.lean) | 182 | Images of special WNUs, inverse images and subdirect projections of centers, nonempty intersections, products and absorption. | `map_spike`, `special_wnu_image`, `central_preimage`, `central_absorbing`, `special_wnu_pi`, `binaryFree_pi`, `central_projection`, `special_wnu_prod`, `binaryFree_prod`, `central_inter`, `central_product`, `central_power` |
| [CenterEssential](ZhukCSP/CenterEssential.lean) | 229 | Generated crosses exclude outside diagonal points. Doubling an essential block contradicts absorption, yielding a ternary term for every center (7.10 and Corollary 7.10.2). | `generated_contains`, `generated_closed`, `generated_le`, `central_cross_excludes`, `EssentialBlock.double`, `center_no_essential_triple`, `central_ternary_absorbs` |
| [PolyComplete](ZhukCSP/PolyComplete.lean) | 172 | Interpolation with parameters, the diagonal and subdirect-fiber lemmas (7.11–7.12), simple congruences and binary PC projections. | `power_term`, `polynomial_preserves_reflexive_power`, `pc_diagonal_power`, `pc_congruence_simple`, `pc_subdirect_fibers`, `polynomial_proj`, `polynomial_const`, `polynomial_basic`, `polynomial_comp`, `pc_subdirect_function_or_full`, `pc_binary_rectangularity`, `pc_iff_diagonal_powers` |
| [PCRectangles](ZhukCSP/PCRectangles.lean) | 229 | Four-corner separation and the finite-arity decomposition in Lemma 7.13, with at most one non-PC coordinate. | `full_of_row`, `triple_function_or_full`, `pc_triple_full`, `central_preimage_meets`, `centerFree_pi`, `pc_subdirect_decomposition` |
| [KeyTheorem](ZhukCSP/KeyTheorem.lean) | 182 | An actual simple quotient, lifting all four alternatives, and the PC, bounded-order, higher-arity central-relation and affine cases of 5.1. | `kernelEquiv_hom`, `exists_simple_quotient`, `fourTypes_lift`, `fourTypes_reduce_to_simple`, `fourTypes_of_pc`, `fourTypes_of_cross`, `fourTypes_of_order`, `primeAffineFactor_of_parallelogram`, `fourTypes_of_central_relation`, `primeAffineFactor_arity` |
| [BooleanKey](ZhukCSP/BooleanKey.lean) | 170 | Completeness from Boolean gates, additive Boolean minors and all-arity classification. A four-ary special WNU gives a concrete PC algebra. | `poly_neg`, `poly_and`, `pc_of_boolean_gates`, `negation_of_nonmonotone`, `flip_poly`, `binary_affine_or_pc`, `fourTypes_boolean`, `pc_wnu_witness` |
| [SafeReduction](ZhukCSP/SafeReduction.lean) | 129 | Irreducibility over projected subinstances, nonlinked restriction, the common-term absorbing box and component branching. | `projected_refl`, `restrict_solution_iff`, `safe_nonlinked_pin`, `binary_absorbing_box`, `safe_binary_subdirect`, `linked_component_branches` |
| [CycleReduction](ZhukCSP/CycleReduction.lean) | 101 | A closed walk lifts values to solutions on a simple binary cycle, giving safe restriction for any nonempty chosen part of a domain. | `connects_cast`, `EdgeSequence.lift`, `cycle_value_extends`, `safe_cycle_restriction` |
| [PCRestriction](ZhukCSP/PCRestriction.lean) | 114 | Path-independent transport along bijections and safe repinning for cycle-consistent PC constraints over full carriers. | `realizes_comp`, `rigid_comp`, `rigid_agree`, `rigid_edge`, `permutation_repin`, `pc_safe_restriction` |

## Phase 3 results

**M3 is complete for finite nontrivial single-special-WNU algebras.** The simple case yields either polynomial completeness or an isomorphism to a prime-order sum algebra. The general statement lifts through a maximal proper congruence. With both proper subuniverse alternatives excluded, the proof supplies that congruence, the simplicity and nontriviality of its quotient, and the characteristic bound. [FourTypes](ZhukCSP/FourTypes.lean)

**Theorem 9.7 remains open in general.** In the checked linked rectangular branch, the existing solution may miss the entire proposed block. The theorem on CSP tables requires cycle consistency, linkedness, compatible tables, irreducible anchor congruences, row bridges, rectangularity of the selected coordinate, and a reduced assignment satisfying all other constraints and every strict compatible weakening of the selected constraint. The theorem derives the prime label and produces a solution inside the box. Each coordinate may use binary absorption or a center. The proof requires no hypothesis of subdirectness for the original solutions. The Boolean meet times parity example supplies an old zero-label witness outside the block and a nonzero-label witness inside it. [Network theorem](ZhukCSP/SafeRestriction.lean) · [Concrete example](ZhukCSP/BridgeExamples.lean)

The component descent on fixed variables uses the cardinality of the set of variable–value pairs, equal to the sum of the domain sizes. An expanded covering can duplicate a variable. Across coverings the paper uses the sizes of *distinct* domains in descending order. The natural-valued encoding bounds every collection of new smaller domains below the contribution of one lost larger domain. [DomainRank](ZhukCSP/DomainRank.lean) · [Zhuk, Section 9.2](https://arxiv.org/pdf/1704.01914)

The Phase 3 snapshot has **52 package modules**, including the umbrella, and **6,126 lines** of package Lean. The 433-line audit checks all **314 named theorems** and six additional algebraic or covering constructions. Of the 92 new theorems, 89 use the three standard axioms, one uses classical choice and quotient soundness, and two use none. The full per-declaration output is retained with the build. [Audit source](Audit.lean) · [Kernel transcript](build/phase3-audit.log)

| Module | LOC | Proved results | Lean theorem declarations |
|---|---:|---|---|
| [LinkedQuotients](ZhukCSP/LinkedQuotients.lean) | 114 | A maximal common-neighbor set gives a center. Descent through overlaps gives the full-product or unique-fiber alternative. | `overlap_refl`, `overlap_symm`, `overlap_mono`, `overlap_compatible`, `shared_full_of_no_centers`, `simple_fiber_dichotomy` |
| [EssentialQuasigroup](ZhukCSP/EssentialQuasigroup.lean) | 126 | A smallest deficient projection of the polynomial tables yields a compatible Latin relation. | `latin_of_pairwise_full`, `slice_essential_triple`, `pc_or_latin` |
| [LatinAffine](ZhukCSP/LatinAffine.lean) | 112 | A compatible quasigroup supplies a loop. Special WNU implies interchange, an Abelian group and a prime-sum factor. | `LatinWitness.loop`, `medial_of_special_loop`, `primeAffineFactor_of_latin` |
| [FourTypes](ZhukCSP/FourTypes.lean) | 117 | The general classification, the explicit simple quotient, transfer to a normalized template polymorphism and exclusion of proper totally reflexive invariants of arity at least three under the simple-case hypotheses. | `simple_pc_or_prime`, `fourTypes_simple`, `fourTypes_finite`, `fourTypes_quotient`, `fourTypes_of_wnu_template`, `totally_reflexive_full` |
| [Coverings](ZhukCSP/Coverings.lean) | 115 | Parent maps, nested expanded coverings, lifting assignments and inherited cycle consistency in 6.1. | `ExpandedCover.solution`, `ExpandedCover.oneConsistent`, `Walk.connects_reindex`, `ExpandedCover.parent_walk`, `ExpandedCover.cycleConsistent` |
| [ComponentReduction](ZhukCSP/ComponentReduction.lean) | 97 | Subdirect solutions imply cycle consistency and irreducibility. Component restriction preserves subdirectness and local support under the stated hypotheses, and strictly decreases size at a split root. | `subdirect_cycle_consistent`, `subdirect_irreducible`, `row_in_component`, `component_intersection_one`, `component_subdirect`, `Walk.supports_forward`, `Walk.connects_mono`, `component_meets_reduction`, `component_card_lt` |
| [WalkAlgebra](ZhukCSP/WalkAlgebra.lean) | 91 | One walk for every attainable pair, the linked-value congruence of 6.2 and inheritance of the reduction type by a component. | `universal_walk`, `Walk.closed_on`, `component_subuniverse`, `component_inherits_reduction` |
| [DomainRank](ZhukCSP/DomainRank.lean) | 77 | A radix encoding of distinct domain sizes. Covering preserves rank when every parent is represented. Replacement by smaller domains gives strict descent under the stated lost-domain condition. | `domainShapes_cover_subset`, `shapeRank_cover_le`, `shapeRank_cover_eq`, `shapeRank_drop` |
| [BinaryPropagation](ZhukCSP/BinaryPropagation.lean) | 108 | The binary case of 9.2 and common-term minimal refinement. Every support projection of a restricted row is a nonempty absorber for the original term. | `full_binary_block`, `valid_rows_term`, `binary_support_block`, `minimal_binary_reduction`, `extend_binary_block` |
| [RectangularCoordinates](ZhukCSP/RectangularCoordinates.lean) | 96 | Coordinate congruences, their least strict stable extension and critical rectangular irreducibility (8.11). | `star_strict`, `critical_rectangular_irreducible`, `rectangular_star_weakening` |
| [Bridges](ZhukCSP/Bridges.lean) | 80 | Strict stable projections, bridge composition and its exact diagonal (6.3). | `Bridge.left_extension`, `Bridge.comp_diagonal` |
| [ConstraintBridges](ZhukCSP/ConstraintBridges.lean) | 84 | The bridge across two rectangular coordinates (8.20) and the binary projection construction in 8.21(1). | `kernel_of_rectangular`, `bridge_of_rectangular_corner`, `critical_constraint_bridge` |
| [LinkedBridges](ZhukCSP/LinkedBridges.lean) | 97 | Finite assembly of diagonal pairs into a single bridge and the linked conclusion of 8.22.1 under the row-bridge hypothesis. | `full_diagonal_of_pair_bridges`, `tracks_append`, `bridge_tracks_walk`, `full_bridge_of_linked` |
| [IncidenceBridges](ZhukCSP/IncidenceBridges.lean) | 64 | Routes through adjacent incidences, concatenation and anchoring of row bridges using cycle consistency. | `BridgeRoute.adjacent`, `BridgeRoute.row`, `BridgeRoute.trans`, `BridgeRoute.reflexive`, `anchor_row_bridges` |
| [BridgeCore](ZhukCSP/BridgeCore.lean) | 100 | A full-diagonal bridge forbids a single oriented off-diagonal edge. A smallest carrier supporting an edge then has full binary support. | `bridge_has_another_edge`, `minimal_bridge_full` |
| [BridgeLatin](ZhukCSP/BridgeLatin.lean) | 79 | Pinning an entry yields a Latin relation. The minimal carrier is isomorphic to a prime sum algebra. | `latin_of_minimal_bridge`, `minimal_bridge_prime` |
| [BridgeSupport](ZhukCSP/BridgeSupport.lean) | 74 | Restriction of special WNU operations and extraction of a minimal prime-field core. | `exists_minimal_subset`, `exists_minimal_reflexive`, `special_wnu_subOp`, `exists_prime_bridge_core` |
| [BridgeDifference](ZhukCSP/BridgeDifference.lean) | 41 | Transport of prime differences from that core to the entire minimal reflexive support. | `difference_label_of_bridge` |
| [SelfBridgeLabel](ZhukCSP/SelfBridgeLabel.lean) | 86 | Corollary 8.17.1. Quotient descent and pullback produce the exact support and zero-fiber certificate. | `prime_label_of_self_bridge` |
| [PrimeFibers](ZhukCSP/PrimeFibers.lean) | 69 | A nonempty intersection of absorbing coordinate restrictions preserves attainability of the zero label. | `absorbing_coordinate_box`, `prime_sum_subuniverse_full`, `prime_zero_lifts_absorbing_box` |
| [PrimeBridgeRestriction](ZhukCSP/PrimeBridgeRestriction.lean) | 96 | The split occurrence has the original constraint as its zero fiber and the star-weakening as its projection. Prime-label lifting recovers a reduced solution. | `PrimeBridgeLabel.zero_fiber`, `split_zero_iff`, `split_projection_iff`, `safe_restriction_prime_bridge`, `absorbing_of_binary_or_central` |
| [SplitTables](ZhukCSP/SplitTables.lean) | 68 | Dependent variable domains, coherent assignments and splitting a single occurrence of an actual table. | `Table.splitRow_iff`, `Table.compatible_splitRow`, `splitRow_left_total`, `table_external_closed` |
| [SafeRestriction](ZhukCSP/SafeRestriction.lean) | 82 | Equisatisfiability on linked rectangular networks with anchored row bridges and an all-weaker witness, and on nonfragmented nonlinked irreducible networks with a common binary term. | `safeRestriction_linked_rectangular`, `safeRestriction_nonlinked_binary` |
| [CrucialConstraints](ZhukCSP/CrucialConstraints.lean) | 96 | Minimization under all strict weakenings, realization on surjectively parametrized scopes and criticality of a crucial table. | `exists_crucial_family`, `scoped_crucial_weakening`, `critical_of_crucial_table` |
| [BridgeExamples](ZhukCSP/BridgeExamples.lean) | 84 | Explicit prime-field difference bridges and recovery of a zero-label witness in Boolean meet times ternary parity. | `prime_equality_star`, `prime_bridge_diagonal`, `parity_bridge_recovery` |

## Phase 4 results

**M4 remains open for arbitrary cycle-consistent irreducible instances.** The covering argument now includes both conclusions of Lemma 6.1 under local inhabitation. If an original solution exists, it supplies all the inhabitation hypotheses, including for nullary tables. The maximal one-consistent restriction of given domains has a finite rooted tree formula at each variable. Failure to obtain nonempty domains yields a tree with no possible root value. The ternary-absorption argument combines pairwise feasible center pins into a simultaneous pin. [Cover irreducibility](ZhukCSP/CoverIrreducibility.lean) · [Support trees](ZhukCSP/SupportTrees.lean) · [Center intersections](ZhukCSP/CentralBox.lean)

**The combinatorial termination theorem behind 9.6 is checked.** For Zhuk’s Theorem 8.29, project friendship paths to the last ancestor present at a given date. At each depth cutoff the component of a parent is finite. Its two-step neighborhood bounds the birth dates of children that can stay connected to that parent at the next cutoff. An infinite population of bounded depth must therefore have a disconnected finite stage. A separate lemma proves finite lifetime degree for a stable variable when a new friend replaces its parent. Applying the component theorem to overlapping unfragmented networks gives the final finiteness contradiction on actual constraint scopes. The CSP transformations still have to supply that history, the strict characteristic drops, eventual stability and overlap of the tagged organisms. [Genealogies](ZhukCSP/CoverAncestry.lean) · [Theorem 8.29](ZhukCSP/CoverDescent.lean) · [Application to networks](ZhukCSP/CoverFriendship.lean) · [Zhuk, Theorems 8.29 and 9.6](https://arxiv.org/pdf/1704.01914)

**The PC case at the end of 9.7 has a prime-label lifting proof.** A subdirect compatible relation between an idempotent prime-sum algebra and a binary-absorption-free PC algebra is full. The binary decomposition of a subdirect relation then restores the zero label while fixing all PC coordinates of a second witness. On a network, the weakened assignments must attain each value of each individual eligible PC factor, and one weakened assignment must meet the requested box. The original assignment may miss every proposed block. A linked rectangular row with irreducible anchors and row bridges yields the labelled weakening on the actual network. Deriving the factor coverage and finding a suitable crucial network in all cases are open. [PC lifting](ZhukCSP/PCLabelLifting.lean) · [Network hypotheses](ZhukCSP/NetworkLifting.lean)

**Affine lifting now extends beyond saturated quotient tables.** If a compatible prime-labelled weakening covers the whole parameter group, the parameters at label zero are empty, full, or one fibre of a surjective additive map to the prime field. This permits mixed-characteristic parameter groups. Pulling the labelled assignments back along the parameter homomorphism also handles parameters that represent the same quotient point. For a single characteristic, given membership queries and one included and one excluded parameter, the compiled recovery routine returns a Gaussian row with exactly the desired solution set. Its probe grid has $np$ entries for $n$ parameters over the field with $p$ elements. The construction of the labelled weakening from the full hypotheses of 9.15 and the recursive implementation of the membership queries remain open. [Parameter fibres](ZhukCSP/ParameterFibres.lean) · [Parameter theorem](ZhukCSP/LinearLifting.lean) · [Equation recovery](ZhukCSP/EquationRecovery.lean) · [Zhuk, Theorems 5.7 and 9.15](https://arxiv.org/pdf/1704.01914)

**M5 has a total executable decision procedure with a bounded-search fallback.** It compiles relational atoms, computes binary projection closure, removes unsupported domain values, checks proper binary/central and PC cuts from a fixed-template catalog, tries checked prime-field presentations, and splits affine fibres or individual values when necessary. Saturation and heap closure are explicitly tested before Gaussian elimination. Every recursive child loses at least one variable–value pair. The default entry point can accept an empty catalog and empty chart list. The optimized entry point can discard a complementary branch when a local restriction proof licenses it. M3 proves existence of a catalog for closed domains of a fixed template. Computing that catalog uniformly from an arbitrary input template remains separate. [Decision theorem](ZhukCSP/AlgorithmEntry.lean) · [Cut hypotheses](ZhukCSP/RestrictionPolicy.lean) · [Four-type table](ZhukCSP/Dispatch.lean)

For $n$ variables and carrier size $d$, put $N=nd$. Cycle pruning counts at most $(N+1)(N^2+3)$ projection, pair-filtering and diagonal passes and preserves every solution. If at most $K$ two-child nodes occur along any executed search path, the full run visits at most $(N+1)2^K$ nodes. For $q$ input constraints of arity at most $k$, the single-field chart adds $n$ unary tables and the Gaussian phase costs at most $4((q+n)p^{\max(k,1)+1}+1)(n+1)^2$ field operations and zero tests. These are kernel bounds in distinct cost models. Bounding $K$ by a template constant or replacing fallback search by Zhuk’s nonlinked and weakening recursion, and accounting for bit operations in that recursion, remain open. [Pass counter](ZhukCSP/CycleClosure.lean) · [Search bound](ZhukCSP/AlgorithmBounds.lean) · [Field-operation bound](ZhukCSP/AlgorithmEntry.lean)

The two contradictory Boolean parity constraints on the same three variables survive cycle pruning with all six variable–value pairs. The Gaussian branch rejects them in one search node. With no chart the recursive branch also rejects them. Ten executable checks cover these paths, a satisfiable parity instance, a failed saturation check, empty carriers, nullary tables and equation recovery over the field of order three. The parity decision theorems also have kernel proofs independent of the executable checks. [Examples](ZhukCSP/AlgorithmExamples.lean)

The serial audit passed on **79 freshly compiled package modules**. Phase 4 added **27 modules and 123 named theorems**, bringing the package to **8,399 Lean lines and 437 named theorems**. The 622-line audit reports all 437 theorems, including 29 private declarations, and 14 constructions or executable entry points. It reported zero warnings, zero errors and zero forbidden source tokens. The full build took 85.65 seconds of summed module compilation time. The new modules took 0.79–1.81 seconds each in that build. Of the new theorem reports, 110 use all three permitted axioms, 7 use propositional extensionality and quotient soundness, 2 use propositional extensionality alone, and 4 use none. [Audit source](Audit.lean) · [Per-declaration transcript](build/phase4-audit.log)

| Phase 4 module | LOC | Checked contribution | Named theorems |
|---|---:|---|---|
| [CoverProjection](ZhukCSP/CoverProjection.lean) | 102 | Tables on projected columns and the parent trace of a cover. | `Table.valid_projectOn`, `projected_is_cover`, `walk_of_not_fragmented`, `trace_projected`, `trace_row`, `diagonal_of_no_origin`, `trace_solution`, `same_parent_connects` |
| [CoverIrreducibility](ZhukCSP/CoverIrreducibility.lean) | 107 | Trace paths, domain copies and irreducibility inheritance. | `fragmented_of_trace`, `lift_trace_walk`, `parent_occurs_of_trace`, `subdirect_of_trace`, `trace_subdirect_of_inactive`, `trichotomy`, `irreducible`, `inherits_of_solution` |
| [CoverAncestry](ZhukCSP/CoverAncestry.lean) | 93 | Earlier-time retraction preserves friendship paths and depth bounds. | `past_old`, `past_new`, `past_depth`, `new_depth`, `past_before_birth`, `past_friend`, `Chain.join`, `Chain.reverse`, `Chain.ancestor` |
| [CoverDescent](ZhukCSP/CoverDescent.lean) | 107 | Finite components and the disconnected-stage theorem 8.29. | `neighbors_finite`, `mem_neighbors`, `reachable_children_finite`, `component_finite`, `disconnected_stage` |
| [CoverFriendship](ZhukCSP/CoverFriendship.lean) | 106 | Finite lifetime degree after stability and termination for connected network histories. | `roll_back`, `finite_neighbors_after_stability`, `finite_connected_cover_history` |
| [SupportTrees](ZhukCSP/SupportTrees.lean) | 108 | Tree formulas for maximal one-consistency and the empty-domain obstruction in 9.1. | `SupportTree.root_mem`, `SupportTree.supported`, `SupportTree.conjoin`, `treeDomains_prune`, `enforce_tree_domains`, `tree_obstruction_iff` |
| [ThreeCopy](ZhukCSP/ThreeCopy.lean) | 75 | Three-copy pp weakening, critical tuples and lifting modulo all prime kernels. | `threeCopy_contains`, `threeCopy_compatible`, `threeCopy_strict_iff`, `critical_threeCopy`, `map_heapMinor`, `threeCopy_lifts_linear` |
| [CentralBox](ZhukCSP/CentralBox.lean) | 54 | Ternary absorption combines feasible pairs of pins into a feasible box. | `ternary_box_of_pairs`, `central_copies_hit` |
| [PCLinearSeparation](ZhukCSP/PCLinearSeparation.lean) | 88 | A nontrivial PC algebra cannot be an image of the idempotent sum. The mixed subdirect pair is full. | `pc_maltsev_subsingleton`, `pc_image_of_sum_subsingleton`, `special_sum_of_idempotent`, `pc_prime_pair_full` |
| [PCLabelLifting](ZhukCSP/PCLabelLifting.lean) | 95 | Zero-label intersection of PC fibre conditions. | `prime_zero_lifts_pc_box`, `prime_fiber_meets_pc` |
| [LinearLifting](ZhukCSP/LinearLifting.lean) | 84 | A total prime-labelled affine relation is full or an affine graph. Classification of its zero fibre. | `prime_graph_or_full`, `prime_zero_hyperplane`, `affine_parameter_lifting` |
| [LabelledRestriction](ZhukCSP/LabelledRestriction.lean) | 106 | Strict labelled relaxation of rectangular constraints and parameter lifting. | `restrict_pc`, `parameters`, `labelled_rectangular_weakening` |
| [ParameterFibres](ZhukCSP/ParameterFibres.lean) | 34 | Pullback along an arbitrary parameter homomorphism and the zero-fibre classification in quotient coordinates. | `fibre_parameters` |
| [NetworkLifting](ZhukCSP/NetworkLifting.lean) | 76 | Construction on actual scopes and simultaneous PC restriction under coverage. | `linked_network_label`, `pc_network_restriction` |
| [FiniteDescent](ZhukCSP/FiniteDescent.lean) | 50 | Shrinking finite fixpoints with invariant and cost proofs. | `fixed`, `subset`, `invariant`, `cost_le` |
| [PairClosure](ZhukCSP/PairClosure.lean) | 81 | Intersection of binary row projections, pair closure and lifting along every specified walk. | `pairClose_spec`, `pairClose_keeps`, `pairSeed_solution`, `pairSeed_card`, `pair_fixed_connects` |
| [CycleClosure](ZhukCSP/CycleClosure.lean) | 71 | Executable repeated diagonal pruning, exact solution preservation, idempotence and pass bounds. | `cyclePass_subset`, `cyclePass_solution_iff`, `cyclePrune_solution_iff`, `cyclePass_fixed_consistent`, `cyclePrune_consistent`, `cyclePrune_idempotent`, `cyclePrune_pass_bound`, `cyclePrune_size_bound` |
| [CycleAlgebra](ZhukCSP/CycleAlgebra.lean) | 56 | Local and final pruning preserve the domain operations. | `Table.valid_closed`, `pairSeed_closed`, `pairStep_closed`, `pairClose_closed`, `cyclePass_closed`, `cyclePrune_closed` |
| [Dispatch](ZhukCSP/Dispatch.lean) | 73 | A genuine proper cut from each applicable four-type witness and existence of a fixed-template cut table. | `proper_fibre`, `fourTypes_cut`, `exists_dispatch_table` |
| [AffineDecision](ZhukCSP/AffineDecision.lean) | 99 | Checks for fibre saturation and affine closure before exact Gaussian decision. | `affineTest_iff`, `imageTable_solution`, `unary_iff`, `quotient_solvable_iff`, `attempt_correct` |
| [EquationRecovery](ZhukCSP/EquationRecovery.lean) | 73 | Reconstruction of the one-field equation from axis probes and a labelled zero-fibre theorem. | `axisCoefficient_eq`, `recoverEquation_correct`, `axis_query_count`, `recover_zero_fibre` |
| [SearchCuts](ZhukCSP/SearchCuts.lean) | 110 | Strict splitting, candidate enumeration and the singleton and empty-domain cases. | `side_solution_iff`, `split_sat`, `side_card_lt`, `select_none`, `local_of_solution`, `singleton_leaf` |
| [Algorithm](ZhukCSP/Algorithm.lean) | 171 | Four-type dispatch, Gaussian attempts and recursive search correctness. | `check_both_safe`, `tryCharts_correct`, `prepare_leaf`, `run_correct`, `solve_iff`, `sound`, `complete` |
| [AlgorithmBounds](ZhukCSP/AlgorithmBounds.lean) | 81 | Explicit bounds on actual search nodes and filtering passes. | `one_bounded`, `two_bounded`, `passLimit_mono`, `run_bounded`, `search_size_bound` |
| [RestrictionPolicy](ZhukCSP/RestrictionPolicy.lean) | 63 | Exact local restriction premises and the nonlinked guard. | `guard_of_zhuk_laws`, `guard_nonlinked`, `solveWith_iff` |
| [AlgorithmEntry](ZhukCSP/AlgorithmEntry.lean) | 52 | Semantic equivalence for relational CSP inputs and the Gaussian bound for chart tables. | `Algorithm.decideInstance_iff`, `gaussian_bound` |
| [AlgorithmExamples](ZhukCSP/AlgorithmExamples.lean) | 51 | Parity witnesses for search success and failure. | `parity_satisfied`, `parity_conflict`, `parity_feasible` |

## Phase 5 results

**Theorem 9.4 is proved for finite special-WNU domains.** Given a one-consistent PC reduction of an irreducible, unfragmented, nonlinked instance, there is a proper domain reduction with subdirect solutions and a finite strategy of minimal nonlinear reductions ending inside the prescribed PC domains. The Lean statement assumes center-free original domains. The paper’s PC-reduction convention also excludes proper binary absorbers. At the first step, select a value component through a value of the prescribed box. Irreducibility gives subdirect solutions on that component. Unused variables keep their original domains at this step. On subsequent steps the PC conditions are traced through common-term binary absorbers and centers. Each strict step removes a variable–value pair. Existence of a solution in the prescribed PC domains is never an input. The proof uses the finite relation of all solutions to choose some minimal steps. Its cardinal descent bounds their number without giving a polynomial cost for finding them. [Statement and proof](ZhukCSP/Theorem94.lean) · [Strategy constructors](ZhukCSP/MinimalStrongDescent.lean) · [Zhuk, §§6.5 and 9.1](https://arxiv.org/pdf/1704.01914)

**The central and PC constructions of 9.2–9.3 are proved at a cycle-consistent parent.** A realization assigns values to distinct occurrences in a rooted support tree. Any two occurrences can be prescribed along their connecting walk and extended to a realization. Thus a block meeting each closed walk at both ends supplies the necessary pair tests. The central intersection theorem or the PC factor decomposition then gives the full box and its root projection. Minimizing the one-consistent refinement proves minimality at each individual variable. This includes refinement of a prescribed box whose own domains are only one-consistent. For a general strategy prefix, deriving the closed-walk test at its last parent still requires the mixed-type intersection argument of 8.26 and 8.26.1. The nonlinear cases of 8.5 are also proved for a prescribed reduction. One reduced solution and original subdirectness imply reduced subdirectness for binary, central, and eligible PC steps. [Tree occurrences](ZhukCSP/TreePaths.lean) · [Minimal strategies](ZhukCSP/MinimalStrategies.lean) · [Subdirect projections](ZhukCSP/MinimalNonlinearProjection.lean)

**The uniform-incidence case of 9.13 is proved for all three nonlinear reduction types.** Suppose the link congruence at each component incidence equals the congruence of that table there. Use the actual connected component of the graph of adjacent rectangular constraints. Its original solutions are subdirect, it has one reduced solution, and the minimal incidences at each of its variables are pairwise adjacent. The theorem proves that the finite T3 predicate has no reduced solution. Minimality and adjacency force every outside incidence at a marked variable to contain the component incidence strictly. Transport through a rectangular binary projection identifies the least strict supercongruences at the two ends. Paths then propagate equality in these quotients through the actual copied cover tables. An unmarked variable anchors the path. If every variable is marked, a crucial witness passes all the covers and a reduced component solution can be chosen at an anchor and glued into it. The proof handles components with several boundary variables. [Theorem and hypotheses](ZhukCSP/Theorem913Uniform.lean) · [Local transport](ZhukCSP/RectangularShadow.lean) · [Path and gluing proof](ZhukCSP/T3UniformComponent.lean) · [Zhuk, Lemma 9.13](https://arxiv.org/pdf/1704.01914)

**A nonuniform component must have an outside incidence that fails to contain its link.** If an inside link contains an extra pair beyond a table incidence, weakening only that coordinate gives a strict compatible weakening. Cruciality supplies an assignment to its cover. If all outside incidences contained the corresponding links at boundary variables, a reduced component solution would repair this assignment throughout the component. The resulting contradiction proves existence of a specific outside incidence and a linked pair it separates. This eliminates the first nonuniform subcase of 9.13 for minimal nonlinear reductions and permits unmarked variables when the same inclusions hold. The remaining crossing case requires the auxiliary formula and separating-subconstraint argument of §9.2. [One-coordinate weakening](ZhukCSP/OneCoordinateShadow.lean) · [Boundary obstruction](ZhukCSP/T3LinkObstruction.lean)

**The covering results now apply to actual finite tables.** T1 produces a crucial family of compatible weakenings on distinct-variable scopes. T2 and T3 build the original rows, copied covers, stars and optimal-congruence tests on tagged variables. The row-retention statement of 8.24 identifies every original crucial relation in an unsatisfiable child and detects each essential occurrence. After a successful unsatisfiability argument, T1/T2 and T1/T3 preserve an occurring old variable, giving the common-variable clauses of 9.12 and 9.14. This uses an original occurrence of the split variable for T2, and an inhabited inside table for T3. Cruciality itself rules out fragmentation, and a child friendship projects to a friendship of its parents. The finite-history consequence of 8.29 now takes crucial networks. It still requires bounded genealogy, a valid assignment of organism tags, and overlap of those tags after their characteristics are attached. [Cover transformations](ZhukCSP/CrucialCoverTransformations.lean) · [Retained variables](ZhukCSP/SharedCoverVariables.lean) · [Application of 8.29](ZhukCSP/CrucialCoverHistory.lean)

The final serial build and audit took **148.30 seconds**. All **133 package modules** produced fresh object files. The 54 new modules contain **3,780 lines** and **198 named theorems**, with individual build times of **0.90–1.36 seconds** in that run. Including the umbrella, the package has **12,182 Lean lines and 635 named theorems**. The 943-line audit produced **660 distinct axiom reports** covering all 635 theorems and 25 constructions or entry points. There were zero errors, zero warnings and zero matches for the seven forbidden tokens in the raw Lean sources, including comments. The aggregate dependency set is exactly `{propext, Classical.choice, Quot.sound}`. Each of `zhuk_9_4`, `zhuk_9_13_uniform_nonlinear` and `crucial_nonuniform_crossing` uses those three axioms. [Serial audit transcript](build/phase5-audit.log)

### Module and theorem inventory

The following rows use source-local declaration names. The audit prints each fully qualified name. [Audit source](Audit.lean)

| Module | Lines | Result | Proved theorems |
|---|---:|---|---|
| [TreeOccurrences](ZhukCSP/TreeOccurrences.lean) | 104 | Occurrence indices and equivalence between realizations and rooted support. | `label_root`, `mem_of_realizes`, `holds_iff_realizes`, `realizes_restrict` |
| [TreeGluing](ZhukCSP/TreeGluing.lean) | 77 | Extending prescribed branches through a common supporting table row. | `fill_root`, `root_mem_realization`, `glue_row_one`, `glue_row_two`, `path_to_root`, `path_from_root` |
| [TreePaths](ZhukCSP/TreePaths.lean) | 84 | Extension of any pair of occurrences, including two copies of the same variable. | `meet_pair_cross`, `row_pair_cross`, `occurrence_pair_extension`, `equal_parent_pair` |
| [TreeAlgebra](ZhukCSP/TreeAlgebra.lean) | 86 | Pointwise special WNU and surjective coordinate homomorphisms for realizations. | `OpValue.unique`, `OpValue.mem`, `OpValue.agree`, `realizes_pointwise`, `relation_closed`, `coord_hom`, `coord_onto`, `realization_special` |
| [TreePins](ZhukCSP/TreePins.lean) | 61 | Closed-walk tests and exact root images under domain restrictions. | `cycle_loops_meet`, `pinned_pair`, `holds_pin_iff`, `pinned_root_image` |
| [StrategyBoxes](ZhukCSP/StrategyBoxes.lean) | 90 | Root images for an existing one-consistent domain box refined at one variable. | `mem_boxDomains`, `refineAt_same`, `refineAt_other`, `box_root_image`, `realizes_mono`, `extend_inside`, `refineAt_pairs` |
| [CentralFamilies](ZhukCSP/CentralFamilies.lean) | 78 | Common ternary absorbing term for a finite family of centers and the intersection theorem. | `central_univ`, `central_finite_inter`, `central_image_onto`, `common_central_term`, `central_family_hit` |
| [StrategyRefinement](ZhukCSP/StrategyRefinement.lean) | 78 | Tree-defined domain enforcement and coordinatewise minimality. | `StrategyReduction.full`, `StrategyReduction.fiber_nonempty`, `enforce_box_reduction`, `enforce_refineAt_subset`, `minimal_strategy_of_refinements` |
| [CentralStrategies](ZhukCSP/CentralStrategies.lean) | 71 | Central projection, extension and minimality. | `SupportTree.central_box_projection`, `central_refine_at`, `extend_central_block`, `minimal_central_strategy` |
| [PCStrategyFactors](ZhukCSP/PCStrategyFactors.lean) | 82 | PC fibers, finite intersections and the full-or-fiber alternative. | `pc_univ`, `pc_finite_inter`, `polynomiallyComplete_of_equiv`, `pc_hom_fiber`, `pc_neighbor_fiber` |
| [PCStrategyPairs](ZhukCSP/PCStrategyPairs.lean) | 91 | Simultaneous PC pins with one exceptional root coordinate. | `realize_pc_pairs`, `pc_pins_with_root`, `pc_factor_box_projection` |
| [PCStrategyProjection](ZhukCSP/PCStrategyProjection.lean) | 59 | Projection through all PC quotient factors of a finite box. | `pc_block_box_projection`, `SupportTree.pc_box_projection` |
| [MinimalStrategies](ZhukCSP/MinimalStrategies.lean) | 67 | PC refinement and prescribed central and PC minimal blocks. | `pc_refine_at`, `extend_pc_block`, `minimal_pc_strategy`, `minimal_strategy_in_center`, `minimal_strategy_in_pc_block` |
| [MinimalProjections](ZhukCSP/MinimalProjections.lean) | 77 | Minimal central and PC reductions preserve subdirectness when a reduced solution exists. | `tableSolutions_closed`, `solution_eval_onto`, `subdirect_of_minimal_projections`, `minimal_center_solutions_subdirect`, `minimal_pc_solutions_subdirect` |
| [PCClassIntersection](ZhukCSP/PCClassIntersection.lean) | 67 | Trace of an eligible PC block on a congruence class. | `centerFree_image`, `pc_class_constant_or_onto`, `pc_trace_on_class` |
| [InducedDomains](ZhukCSP/InducedDomains.lean) | 57 | Restricted domain operations and actual value-congruence classes. | `domainIncl_injective`, `domainIncl_hom`, `special_wnu_of_injective`, `Table.compatible_induced`, `component_as_class`, `component_fiber_closed` |
| [ComponentStrategies](ZhukCSP/ComponentStrategies.lean) | 87 | Proper subdirect component with one-consistent PC trace when all variables occur. | `restrictDomains_subset`, `component_pc_strategy`, `nonlinked_pc_component` |
| [PCStrongImages](ZhukCSP/PCStrongImages.lean) | 61 | Binary and central images cover the binary projections of eligible PC factors. | `AbsorberOrCenter.closed`, `AbsorberOrCenter.onto`, `centerFree_prod`, `strong_preserves_pc_pair` |
| [PCStrongIntersection](ZhukCSP/PCStrongIntersection.lean) | 66 | Simultaneous PC pins survive a binary or central restriction. | `strong_meets_pc_pins`, `pc_trace_on_strong` |
| [UniformStrongSteps](ZhukCSP/UniformStrongSteps.lean) | 63 | Common binary absorbing term and central boxes on products and trees. | `StrongStep.at_domain`, `binary_term_box`, `binary_term_image`, `SupportTree.strong_box` |
| [PCStrategyTraces](ZhukCSP/PCStrategyTraces.lean) | 81 | Preservation of a target PC trace and the final minimal PC step. | `PCTrace.of_reduction`, `SupportTree.realizes_inside_iff`, `PCTrace.descend`, `PCTrace.finish` |
| [SolutionScope](ZhukCSP/SolutionScope.lean) | 58 | Choosing a subdirect minimal central reduction via the finite solution relation. | `solutionTable_compatible`, `solutionTable_of_solution`, `solutionTable_subdirect`, `subdirect_minimal_center` |
| [SubdirectBinaryStrategy](ZhukCSP/SubdirectBinaryStrategy.lean) | 58 | Choosing minimal common-term absorbing domains with subdirect solutions. | `subdirect_minimal_binary` |
| [MinimalStrongDescent](ZhukCSP/MinimalStrongDescent.lean) | 67 | Strict strong reduction, eligibility and finite nonlinear strategy constructors. | `MinimalStrongStep.strong`, `strict_of_proper_pin`, `choose_minimal_strong`, `MinimalNonlinearStrategyTo.mono` |
| [NonlinearStrategy](ZhukCSP/NonlinearStrategy.lean) | 49 | Cardinality induction for a PC trace and 9.4 on occurring variables. | `strategy_to_pc_trace`, `nonlinked_pc_minimal_strategy` |
| [ActiveComponents](ZhukCSP/ActiveComponents.lean) | 70 | Proper component restriction with unchanged domains on unused variables. | `active_component_one`, `active_component_live`, `active_component_subdirect`, `active_component_proper` |
| [Theorem94](ZhukCSP/Theorem94.lean) | 72 | Nonlinked irreducible PC strategy on arbitrary finite variable sets. | `zhuk_9_4` |
| [MinimalNonlinearProjection](ZhukCSP/MinimalNonlinearProjection.lean) | 45 | The three nonlinear cases of 8.5 for prescribed reductions. | `minimal_binary_solutions_subdirect`, `minimal_nonlinear_solutions_subdirect` |
| [ConstraintCovers](ZhukCSP/ConstraintCovers.lean) | 75 | Strict compatible table covers and representation of relations on a given scope. | `relationCover_closed`, `subset_relationCover`, `critical_relation_cover`, `Table.view_onto`, `Table.mem_onScope`, `Table.valid_onScope`, `Table.compatible_onScope`, `Table.valid_cover` |
| [Crucialization](ZhukCSP/Crucialization.lean) | 68 | T1 construction on finite tables and the least cover of a crucial row. | `exists_crucial_network`, `CrucialIn.least_cover` |
| [OptimalBridges](ZhukCSP/OptimalBridges.lean) | 78 | Simultaneously maximal reflexive diagonal and equality at adjacent incidences. | `ReflexiveBridge.comp`, `exists_optimal_bridge`, `optimalDiagonal_le_of_adjacent`, `optimal_eq_of_adjacent` |
| [IncidenceAdjacency](ZhukCSP/IncidenceAdjacency.lean) | 59 | Third-congruence criterion of 8.19 and the final algebraic obstruction of 9.11. | `adjacent_of_equal_intersection`, `nonadjacent_split_obstruction`, `nonadjacent_linear_split` |
| [TaggedCoverRows](ZhukCSP/TaggedCoverRows.lean) | 95 | Fresh variable copies, inherited domains and original, shadow and link constraints. | `copyParent_side`, `copySide_of_parent`, `copySide_agree`, `mem_copyDomains`, `Table.valid_renameSide`, `link_iff`, `expanded_parent` |
| [RectangularIncidences](ZhukCSP/RectangularIncidences.lean) | 77 | Incidence congruences from shared tails and coordinatewise saturation of tables. | `Table.split_local`, `RectangularIncidences.replace_one`, `RectangularIncidences.saturated` |
| [CrucialCoverTransformations](ZhukCSP/CrucialCoverTransformations.lean) | 75 | Actual T2 and T3 rows, unique optimal linking relation and expanded covers. | `t3Delta_agrees`, `t2_expanded`, `t3_expanded` |
| [T3Assignments](ZhukCSP/T3Assignments.lean) | 69 | Assignment semantics of all four sorts of T3 constraint. | `sideValues_mem`, `link_sideValues`, `t3_inside`, `t3_outside`, `t3_shadow`, `t3_star`, `t3_optimal` |
| [T3Gluing](ZhukCSP/T3Gluing.lean) | 85 | Gluing on a cut and the necessary multiple boundary of a crucial subdirect component. | `glue_constraint_cut`, `crucial_multiple_boundary`, `t3_single_boundary`, `t3_single_boundary_central`, `t3_single_boundary_pc` |
| [T3IncidenceGluing](ZhukCSP/T3IncidenceGluing.lean) | 74 | Restricted T3 unsatisfiability from computable local binary inclusions. | `t3_allowed_of_solution`, `t3_glue_by_incidences`, `t3_absence_of_incidence_tests` |
| [T2Obstructions](ZhukCSP/T2Obstructions.lean) | 81 | Three-value completion and necessary strict-star pair for a surviving T2 assignment. | `t2_glue_parent`, `t2_missing_pair`, `t2_absence_of_star_intersection` |
| [CrucialCoverOrigins](ZhukCSP/CrucialCoverOrigins.lean) | 80 | Semantic retention of parent relations and coverage of essential columns. | `Origin.contains_rows`, `Origin.pulled_closed`, `Origin.pulled_satisfied`, `retains_crucial_rows`, `Origin.hits_essential` |
| [CoverDisagreement](ZhukCSP/CoverDisagreement.lean) | 62 | A failed covered assignment detects a differing original coordinate. | `ExpandedCover.detects_change`, `CopyRow.satisfied_diagonal` |
| [RetainedCopies](ZhukCSP/RetainedCopies.lean) | 54 | Retention through a further T1 weakening and the tag agreement implication. | `retained_copy_variable`, `retained_copy_tag` |
| [SharedCoverVariables](ZhukCSP/SharedCoverVariables.lean) | 64 | Common-variable clauses for T1 after T2 or T3 when reduced unsatisfiability survives. | `t2_shared_variable`, `t3_shared_variable` |
| [CrucialCoverHistory](ZhukCSP/CrucialCoverHistory.lean) | 53 | Cruciality rules out fragmentation, parent friendship and the 8.29 specialization. | `CrucialIn.not_fragmented`, `ExpandedCover.parents_neighbors`, `finite_crucial_cover_history` |
| [IncidenceComponents](ZhukCSP/IncidenceComponents.lean) | 59 | Actual adjacency components, nonfragmentation and minimal incidences below a given row. | `rowAdjacent_symm`, `incidenceComponent_closed`, `incidenceComponent_not_fragmented`, `minimal_incidence_below` |
| [CongruenceTransport](ZhukCSP/CongruenceTransport.lean) | 72 | Least strict congruence above an irreducible incidence and transport through rectangular relations. | `congruenceSuccessor_least`, `transport_on_rows`, `transport_strict`, `least_congruence_correspondence` |
| [RectangularShadow](ZhukCSP/RectangularShadow.lean) | 66 | Projection and propagation from original rows to the strict compatible cover. | `Table.pairImage_compatible`, `pairImage_subdirect`, `Table.shadow_pair`, `Table.shadow_transports` |
| [ComponentIncidences](ZhukCSP/ComponentIncidences.lean) | 57 | Component links identify binary projection kernels and force rectangular projections. | `Table.pairImage_flip`, `connected_of_pairImage`, `pairImage_incidence`, `pairImage_rectangular` |
| [ComponentShadowPaths](ZhukCSP/ComponentShadowPaths.lean) | 61 | Propagation between an original assignment and a cover assignment along component walks. | `component_least_successor`, `component_shadow_path` |
| [T3RectangularPaths](ZhukCSP/T3RectangularPaths.lean) | 47 | Restoring all copies via the least strict supercongruences and an unsplit anchor. | `t3_absence_rectangular_paths` |
| [T3UniformComponent](ZhukCSP/T3UniformComponent.lean) | 61 | Gluing through a crucial witness when every component variable is split. | `t3_absence_uniform_component` |
| [Theorem913Uniform](ZhukCSP/Theorem913Uniform.lean) | 64 | Outside strictness from adjacent minima and the uniform nonlinear case of 9.13. | `uniform_outside_strict`, `zhuk_9_13_uniform_nonlinear` |
| [OneCoordinateShadow](ZhukCSP/OneCoordinateShadow.lean) | 54 | Repairing one shadow coordinate in a prescribed supercongruence and extending value links across walks. | `RectangularIncidences.shadow_one_coordinate`, `connected_along_scope_walk` |
| [T3LinkObstruction](ZhukCSP/T3LinkObstruction.lean) | 84 | A nonuniform crucial component forces a separated linked pair at an outside incidence. | `crucial_nonuniform_crossing` |

## Phase 6 results

**Mixed strategies.** Theorem 8.26 moves a row that satisfies final pins through one reduction when either that reduction or the pins are nonlinear. Iterating the result carries nonlinear pins through an arbitrary finite sequence of all four types. The unpinned relation must be subdirect at each stage. The proof forms the algebra of old witnesses satisfying just the exposed domains, then intersects the four types of blocks on that algebra. A linear domain step is a closed union of classes of the intersection of the prime-quotient kernels. A binary step uses one common absorbing term. Stage inclusion certifies that the operations restrict. The algebraic intersection allows equality steps and works without the exclusion of proper absorbers and centers on intermediate PC or linear steps. It therefore covers the proper, eligible steps of a strategy in §6.5. [Theorem 8.26](ZhukCSP/Theorem826.lean)

On a support tree, one-consistency supplies the necessary subdirectness. Cycle consistency of the initial network supplies equal values at the two chosen occurrences. In an expanded cover the occurrences may have different names with the same parent. This proves 8.26.1 for finite support trees and discharges the loop condition for central and PC blocks. Theorems 9.2 and 9.3 now apply to a prescribed block or a prescribed one-consistent reduction after any mixed prefix. They give fiberwise minimality in the binary, central and eligible PC cases. [Expanded-cover trees](ZhukCSP/CoverStrategyRestriction.lean) · [Theorems 9.2 and 9.3](ZhukCSP/Theorems92and93.lean)

**Affine projections.** Lemma 8.5 applies directly to a single subdirect constraint in any ambient instance. If its intersection with the minimal reduction is inhabited, each surviving value occurs in a retained row of that constraint. Applied to the entire subdirect solution relation, the same argument proves subdirectness after any inhabited minimal reduction. The proof handles mixed primes via squarefree-exponent character separation. The image of a nonempty linear box on a binary-absorption-free output is closed and saturated under its prime kernel. Fiberwise minimality then forces the image to be the whole chosen class. This supplies the fourth case beside the three nonlinear cases. [Linear box projections](ZhukCSP/LinearBoxProjection.lean) · [Lemma 8.5 on individual tables](ZhukCSP/LocalStrategyProjections.lean) · [Solution-set form](ZhukCSP/MinimalLinearProjections.lean)

**Crucial subconstraints.** From the subdirect projection of the subnetwork, the nonempty exterior projection and their disjointness, the kernel constructs a finite nonempty separating family of literal copies. The projections are subdirect key relations. For each member, its key tuple extends through the exterior and every other member. A failing parallelogram cut puts that same tuple in the three-copy enlargement. This proves the separation and key-relation conclusions of 9.5. When the prime quotients separate the exposed points, every cut of each selected member is rectangular. In 9.9 the three-copy replacement also preserves feasibility whenever the exterior projection is saturated under the coordinatewise prime kernels. Private-variable domains in these network results may be nonaffine. [Separating networks](ZhukCSP/SeparatingNetworks.lean) · [Affine boundary cases](ZhukCSP/AffineSeparation.lean)

**Strategy descent in 9.9.** For an arbitrary cut, one heap term completes the missing corner modulo all the terminal prime kernels. The doubled occurrence relation is subdirect at every subdirect stage of the original relation. This proves 8.28 for any nonlinear prefix followed by a linear reduction. Case 2 of 9.9 then constructs the hidden domains, proves their linearity, and witnesses every projected value for such a history. A distinct result covers general mixed histories once the initial projected relation hits the terminal classes. It uses the prescribed hidden projections at intermediate linear steps, exactly as in the second induction of Case 2. Obtaining that initial hit from three old rows for arbitrary intermediate linear restrictions still requires the general 8.27–8.28 argument. [Three-copy descent](ZhukCSP/ThreeCopyStrategy.lean) · [Projected linear extension](ZhukCSP/BoundaryStrategyStages.lean) · [Case 2](ZhukCSP/CaseTwoLifting.lean) · [Zhuk, §§8.6 and 9.2](https://arxiv.org/pdf/1704.01914)

The 37 added modules contain 2,417 lines and 127 named theorems. With the umbrella the package has 170 modules and 14,604 lines. The audit covers all 762 named theorems and 33 additional declarations. [Kernel audit transcript](build/phase6-audit.log)

| Module | LOC | Checked result | Theorem declarations |
|---|---:|---|---|
| [SumAbsorption](ZhukCSP/SumAbsorption.lean) | 64 | Additivity of terms and absence of proper inhabited absorbers, centers and PC blocks in an idempotent abelian sum. | `sum_term_add`, `sum_absorber_full`, `sum_centerFree`, `sum_binaryFree`, `sum_pc_block_full` |
| [AffineStrategyFibers](ZhukCSP/AffineStrategyFibers.lean) | 79 | Sum labels, heap evaluation, finite translated images and surjective presentations. | `SumFiber.preimage`, `SumFiber.inter_family`, `sum_label_heap`, `normalize_sum_label`, `SumFiber.onto_presentation` |
| [LinearStrategyBlocks](ZhukCSP/LinearStrategyBlocks.lean) | 70 | The joint prime-quotient map and a coset label for every inhabited linear block. | `primeCoordinates_kernel`, `primeCoordinates_hom`, `primeCoordinates_idem`, `LinearStrategyBlock.sumFiber` |
| [MixedBlockIntersections](ZhukCSP/MixedBlockIntersections.lean) | 63 | Intersections among binary, central, PC and sum-fiber restrictions. | `binary_meets_center`, `pc_image_block`, `nonlinear_meets_sumFiber`, `strong_meets_pc_block` |
| [StrategyBlockTraces](ZhukCSP/StrategyBlockTraces.lean) | 94 | PC coordinates and traces on typed subalgebras. | `StrategyKind.closed`, `pc_block_singleton_or_full`, `StrategyKind.pc_coordinate`, `StrategyKind.pc_trace` |
| [StrategyBlockBoxes](ZhukCSP/StrategyBlockBoxes.lean) | 80 | Traces of all types, homogeneous boxes and intersection of PC pins. | `StrategyKind.trace`, `StrategyKind.inter_family`, `StrategyKind.box`, `pc_family_hit`, `hit_with_one_more` |
| [MixedStrategyIntersection](ZhukCSP/MixedStrategyIntersection.lean) | 67 | Simultaneous intersection of two types of restrictions under the hypotheses of 7.33. | `binary_pins_in_closed`, `mixed_block_intersection` |
| [MixedStrategyPrefixes](ZhukCSP/MixedStrategyPrefixes.lean) | 77 | Finite typed restriction sequences and operation-preserving domain inclusions. | `Inside.refl`, `Inside.trans`, `domainBlock_typed`, `Prefix.first`, `Prefix.last`, `Prefix.inside`, `fits_mono` |
| [ExposedWitnesses](ZhukCSP/ExposedWitnesses.lean) | 76 | Witness algebras with exposed positions, their projections and restriction images. | `exposed_closed`, `exposed_special`, `exposedCoord_hom`, `exposedCoord_onto`, `exposedIncl_hom`, `exposedIncl_range`, `exposed_edge_range` |
| [ExposedTrace](ZhukCSP/ExposedTrace.lean) | 49 | Transport of the whole first-step restriction through the later exposed domains. | `initial_fullPin`, `Prefix.trace_fullPin` |
| [Theorem826](ZhukCSP/Theorem826.lean) | 86 | Pinned-row descent at all arities and its iteration for a nonlinear terminal type. | `zhuk_8_26`, `Prefix.pinned_final`, `zhuk_8_26_all_arities` |
| [MixedTreePins](ZhukCSP/MixedTreePins.lean) | 72 | Two occurrences in a support tree can hit the same prescribed block. | `realizes_pattern`, `pattern_subdirect`, `pattern_closed`, `mixed_pin_pair` |
| [MixedWalkPins](ZhukCSP/MixedWalkPins.lean) | 53 | Closed walks, occurrence paths and two pins on distinct child variables over a common parent. | `Walk.readBy_step`, `Walk.exists_readBy`, `mixed_loops_meet`, `expanded_tree_mixed_pins` |
| [MixedMinimalStrategies](ZhukCSP/MixedMinimalStrategies.lean) | 57 | Refinement inside a given central or eligible PC reduction along a mixed prefix. | `mixed_central_refine`, `mixed_pc_refine`, `mixed_minimal_center`, `mixed_minimal_pc` |
| [BinaryStrategyRefinement](ZhukCSP/BinaryStrategyRefinement.lean) | 47 | Minimal common-term binary boxes on actual many-sorted domain algebras. | `SupportTree.binary_box_projection`, `minimal_binary_domain_box` |
| [Theorems92and93](ZhukCSP/Theorems92and93.lean) | 57 | All nonlinear kinds of prescribed block and prescribed reduction. | `zhuk_9_3`, `zhuk_9_2` |
| [LinearFiberSizes](ZhukCSP/LinearFiberSizes.lean) | 87 | Translation of fibers, maximal-fiber absorption, uniformity and rectangularity. | `sum_fiber_translate`, `fiberCount_le_output`, `linear_fiberCount_eq`, `linear_fibers_rectangular` |
| [PrimeCharacterSeparation](ZhukCSP/PrimeCharacterSeparation.lean) | 56 | Surjective prime characters separate a finite group of squarefree exponent. | `separating_prime_character`, `strategyExponent_squarefree`, `primeCoordinates_killed` |
| [LinearIncidenceFactors](ZhukCSP/LinearIncidenceFactors.lean) | 67 | Coset description of sum congruences and saturation of rectangular incidences. | `sum_heap`, `sum_quotient_eq`, `linear_incidence_saturation` |
| [LinearBoxProjection](ZhukCSP/LinearBoxProjection.lean) | 79 | Linear projections of nonempty affine boxes on binary-absorption-free coordinates. | `saturated_label_presentation`, `linear_box_projection` |
| [MinimalLinearProjections](ZhukCSP/MinimalLinearProjections.lean) | 55 | Minimal linear blocks are prime-kernel classes and 8.5 holds for all four reductions. | `minimal_linear_iff_class`, `minimal_linear_solutions_subdirect`, `zhuk_8_5` |
| [CopyFormulas](ZhukCSP/CopyFormulas.lean) | 70 | Finite formulas of fresh copies, substitution and its semantics. | `defines_atom`, `contains`, `read_subst`, `defines_subst` |
| [KeyTupleCovers](ZhukCSP/KeyTupleCovers.lean) | 62 | Unary-vector orbit formulas and extraction of a key tuple. | `orbitFormula_defines`, `copyRelations_subst`, `keyTuple_of_maximal_copy` |
| [ThreeCopyPartitions](ZhukCSP/ThreeCopyPartitions.lean) | 65 | Fresh three-copy formulas for arbitrary cuts of dependent products. | `cornerExtension_contains`, `cornerFormula_defines`, `cornerExtension_iff_threeCopy` |
| [CrucialSeparation](ZhukCSP/CrucialSeparation.lean) | 39 | Finite key separators and a three-copy witness for each nonrectangular cut. | `exists_key_copy_separators`, `separating_tuple_in_threeCopy` |
| [SubconstraintCopies](ZhukCSP/SubconstraintCopies.lean) | 90 | Literal renamed network copies, their expanded-cover map and projected solution sets. | `boundaryRelation_iff`, `parent_site`, `mem_domains`, `defines_network` |
| [SeparatingNetworks](ZhukCSP/SeparatingNetworks.lean) | 35 | Key separators as actual subnetworks with fresh private variables. | `separating_key_subnetworks` |
| [AffineCornerCompletion](ZhukCSP/AffineCornerCompletion.lean) | 75 | One row matching a corner in every prime quotient and closure of projected and copied relations. | `cornerExtension_lifts_primeKernel`, `cornerExtension_meets_linear_box`, `CopyFormula.defines_closed`, `boundaryRelation_closed`, `copy_subnetwork_rectangular_of_linear_boundary` |
| [AffineSeparation](ZhukCSP/AffineSeparation.lean) | 64 | Rectangular key separators on separated boundaries and three-copy equivalence for saturated exteriors. | `separating_rectangular_subnetworks`, `threeCopy_network_extension_iff`, `threeCopy_network_extension_of_saturated_exterior` |
| [ProjectedStrategyDescent](ZhukCSP/ProjectedStrategyDescent.lean) | 58 | Pinned-row descent through intermediate linear steps with the prescribed hidden projections. | `HiddenProjections.fits`, `ProjectedPrefix.toPrefix`, `ProjectedPrefix.pinned_final` |
| [CornerStrategyStages](ZhukCSP/CornerStrategyStages.lean) | 60 | Closure and subdirectness of the doubled occurrence relation and its typed corner semantics. | `cornerRows_diagonal`, `cornerRows_subdirect`, `cornerRows_closed`, `cornerRows_of_corners`, `cornerRows_typed` |
| [ThreeCopyStrategy](ZhukCSP/ThreeCopyStrategy.lean) | 70 | Completion after nonlinear prefixes and the specified mixed-prefix case. | `projected_threeCopy_meets_linear`, `NonlinearPrefix.projected`, `zhuk_8_28_nonlinear_prefix` |
| [LinearHiddenDomains](ZhukCSP/LinearHiddenDomains.lean) | 63 | Affine extension to all hidden coordinates with exact subdirect projections. | `linear_hidden_domain_extension`, `linear_hidden_domains_of_corner` |
| [BoundaryStrategyStages](ZhukCSP/BoundaryStrategyStages.lean) | 67 | Frozen boundary projections, their inherited operations and the mixed-history hidden-domain extension. | `boundaryAt_subdirect`, `boundaryAt_closed`, `NonlinearPrefix.markInside`, `projected_linear_extension` |
| [CaseTwoLifting](ZhukCSP/CaseTwoLifting.lean) | 55 | Affine extension in 9.9 from three old projected rows after a nonlinear history. | `nonlinear_prefix_boundary_corner`, `case_two_nonlinear_history` |
| [LocalStrategyProjections](ZhukCSP/LocalStrategyProjections.lean) | 60 | Lemma 8.5 for a single subdirect relation or table in an arbitrary ambient instance. | `zhuk_8_5_relation`, `Table.reduced_rows_subdirect` |
| [CoverStrategyRestriction](ZhukCSP/CoverStrategyRestriction.lean) | 49 | Pullback of reductions through both covering row constructors and 8.26.1 from an original expanded cover. | `mem_restrictedDomains`, `zhuk_8_26_1` |

## Phase 7. Mixed strategies and the rank step for crucial constraints

The serial build and audit passed in 273.3 seconds. All 219 modules have fresh compiled objects. The library contains 17,689 lines including the umbrella and 911 named theorems and lemmas. Phase 7 added 49 modules and 149 named theorems and lemmas. Each new module compiled in 0.95–1.65 seconds on the final run. All 951 axiom reports were matched to declarations. Their union was `{propext, Classical.choice, Quot.sound}`. The full transcript has zero warnings and errors, and a separate scan of the Lean sources including comments found zero forbidden tokens. The audit parser now recognizes apostrophes within Lean declaration names. [Phase 7 audit](build/phase7-audit.log)

| Result | Verified statement in this checkout |
|---|---|
| 8.27 | Given a compatible subdirect binary relation, two mixed prefixes ending in affine blocks, a single row meeting both penultimate domains and the three old corner rows, there is an actual row meeting both final blocks. The two sides can have different prefix lengths. |
| 8.28 | On an arbitrary cut of a finite compatible relation, the three old rows yield a row in all the final linear blocks when the relation stays subdirect along the mixed strategy. The proof includes empty position sets. |
| 8.3 and 8.6 | For all four types, a minimal reduction with a satisfying assignment preserves cycle consistency and irreducibility. The proof needs a single reduced solution and makes no subdirectness assumption on the solution set. The 8.3 projection argument handles binary, central and linear steps. The PC proof uses 7.19 to identify occurrences while retaining surjectivity onto each eligible PC factor. It treats private columns of projected constraints explicitly. |
| Domain rank | For domains carrying restrictions of the fixed template operation, every proper coordinate-minimal step strictly decreases the radix encoding of the sizes of the distinct domains. Equal old carriers may choose different minimal blocks. Coverings preserve coordinate minimality and the rank bound, including when a covering omits a changed variable. |
| 9.8 | For a table with distinct scope variables in a cycle-consistent irreducible instance, a minimal history and a one-consistent strategy prefix, the all-weaker assignment yields a least strict compatible enlargement and the parallelogram property for every cut **assuming 9.7 through the terminal rank**. Witnesses for all one-column deletions also exclude every dummy column. These conclusions concern the table at the original domains. |
| 9.9 | The nonlinear extension of the joint strategy invokes 9.7 for the exterior replacement and the interior separately. The affine extension constructs the new joint stage, realizes every interior coordinate, retains an exterior solution and proves the exact hidden projection identity for use at the next step. Both sides glue once all shared occurring variables have singleton domains. The iteration for arbitrary subnetworks remains open. |
| 9.5 | Every selected key subnetwork carries the lifted minimal step. Its whole reduced solution relation is subdirect, including the fresh private variables. Its terminal rank is below the outer rank whenever the reduced subnetwork has that bound. Each failed cut supplies the same exterior key tuple as a three-copy witness satisfying all other selected relations. The general parallelogram conclusion still requires subnetwork replacement in 9.9. |

The rank order in Section 9 distinguishes initial from terminal domains. At a fixed rank the proof establishes 9.5, 9.6 and 9.7 before 9.8 and 9.9. At the first nonlinear extension in 9.8 or 9.9, the parent can have the current rank. The Lean hypothesis `SafeRestrictionBelow A m (r + 1)` covers that rank and all smaller ones on stages carrying a common template operation. In the proof for a single table, both branches construct a proper minimal child, and the recursive call is justified by `MinimalDomainStep.strict_rank`. This is a local well-founded induction. Closing the simultaneous induction still requires the current-rank 9.7 proof. [Zhuk, Lemmas 8.27–8.28 and Section 9.2](https://arxiv.org/pdf/1704.01914)

### Phase 7 theorem index

**Mixed two-sided descent and the arbitrary-cut lemma**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [StrategyCarriers](ZhukCSP/StrategyCarriers.lean) | 69 | `hom_comp`, `Admissible.hom`, `admissible_id`, `sub_val_admissible`, `restrictMap_hom`, `restrictMap_range` |
| [StrategyPullbacks](ZhukCSP/StrategyPullbacks.lean) | 74 | `Admissible.restrict`, `fromRange_spec`, `fromRange_admissible`, `pullback_step` |
| [StrategyTowers](ZhukCSP/StrategyTowers.lean) | 83 | `Tower.good`, `Tower.injective`, `Tower.append`, `Tower.pull`, `chosen_before`, `pull` |
| [StrategyFlagIntersection](ZhukCSP/StrategyFlagIntersection.lean) | 67 | `SumFiber.inter`, `meet`, `pairPull`, `at_zero`, `split` |
| [StrategySpans](ZhukCSP/StrategySpans.lean) | 84 | `edge_closed`, `ofRelation_edge`, `joined_closed`, `lo_good`, `li_good`, `ro_good`, `ri_good`, `fork_of_three`, `swap_corners` |
| [ThreeRowShift](ZhukCSP/ThreeRowShift.lean) | 73 | `Hom.map_heap`, `heap_same`, `cross_refl`, `cross_closed`, `cross_fork`, `shift_left`, `shift_right`, `shift_cross`, `shift_left_mem`, `shift_right_mem` |
| [ForkFiberRepair](ZhukCSP/ForkFiberRepair.lean) | 61 | `pulled_cross_closed`, `affine_repair`, `nonlinear_repair` |
| [TwoSideHead](ZhukCSP/TwoSideHead.lean) | 60 | `move_inner`, `restrict_left` |
| [TwoSideStrategyDescent](ZhukCSP/TwoSideStrategyDescent.lean) | 61 | `Span.descend_left`, `two_sided_descent`, `zhuk_8_27` |
| [ExposedTowers](ZhukCSP/ExposedTowers.lean) | 60 | `Prefix.exposedTower`, `Prefix.exposedFlag` |
| [CutRowSpans](ZhukCSP/CutRowSpans.lean) | 54 | `cutJoin_closed`, `cutJoin_subdirect`, `splice_fits`, `cutJoin_corner` |
| [Theorem828](ZhukCSP/Theorem828.lean) | 50 | `zhuk_8_28` |
| [MixedCaseTwoLifting](ZhukCSP/MixedCaseTwoLifting.lean) | 82 | `Prefix.markInside`, `mixed_prefix_boundary_corner`, `case_two_exact_box`, `case_two_mixed_history` |

**Boundary projections, walks and minimal reductions**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [MinimalBoxProjection](ZhukCSP/MinimalBoxProjection.lean) | 73 | `minimal_box_output`, `zhuk_8_3` |
| [OccurrenceFormulas](ZhukCSP/OccurrenceFormulas.lean) | 66 | `full_reduced`, `op_value_eq`, `atom_holds` |
| [PathFormulas](ZhukCSP/PathFormulas.lean) | 61 | `point_connects`, `join_connects`, `equalEnds_output` |
| [MinimalPathProjection](ZhukCSP/MinimalPathProjection.lean) | 51 | `reduced_diagonal`, `reduced_full` |
| [NetworkFormulas](ZhukCSP/NetworkFormulas.lean) | 69 | `direct_model`, `edge_connects`, `path_correct`, `reduced_cycles` |
| [ProjectionFormulas](ZhukCSP/ProjectionFormulas.lean) | 50 | `assignment_iff`, `allRows_subdirect` |
| [ProjectedParents](ZhukCSP/ProjectedParents.lean) | 70 | `domain_iff`, `valid_tables`, `is_projected`, `rows_iff`, `solution_rows` |
| [ProjectedPathDescent](ZhukCSP/ProjectedPathDescent.lean) | 48 | `forgetPath_correct`, `reduced_linked` |
| [InhabitedMinimalReductions](ZhukCSP/InhabitedMinimalReductions.lean) | 79 | `MinimalDomainStep.one_of_rows`, `MinimalDomainStep.oneConsistent`, `MinimalDomainStep.cycleConsistent`, `MinimalDomainStep.irreducible`, `zhuk_8_6_nonpc` |

**PC factors, diagonal identifications and Lemma 8.6**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [AbsorbingDiagonal](ZhukCSP/AbsorbingDiagonal.lean) | 31 | `absorbing_diagonal` |
| [PCFullFiberTerm](ZhukCSP/PCFullFiberTerm.lean) | 57 | `pc_full_fiber_term`, `term_full_fiber` |
| [PCDiagonalFibers](ZhukCSP/PCDiagonalFibers.lean) | 49 | `pc_full_diagonal` |
| [PCDiagonalQuotient](ZhukCSP/PCDiagonalQuotient.lean) | 68 | `pc_triple_corners`, `pc_quotient_diagonal` |
| [PCDiagonalSurjection](ZhukCSP/PCDiagonalSurjection.lean) | 74 | `pc_diagonal_minimal`, `zhuk_7_19` |
| [PCEqualizerTrace](ZhukCSP/PCEqualizerTrace.lean) | 45 | `pc_equalizer_trace` |
| [PCProductFactors](ZhukCSP/PCProductFactors.lean) | 65 | `pc_product_factor`, `pc_product_splice` |
| [PCIdentifications](ZhukCSP/PCIdentifications.lean) | 70 | `pc_color_after_joins`, `pc_trace_after_joins` |
| [PCFormulaRows](ZhukCSP/PCFormulaRows.lean) | 58 | `special_pi_all`, `coord_hom'`, `pc_of_subdirect`, `reduced_coord` |
| [PCPathProjection](ZhukCSP/PCPathProjection.lean) | 68 | `pc_full`, `pc_diagonal` |
| [PathRowCoverage](ZhukCSP/PathRowCoverage.lean) | 57 | `OccurrenceFormula.atom_covered`, `PathFormula.join_covered`, `NetworkFormulas.path_covered`, `OccurrenceFormula.Covered.box_pc`, `NetworkFormulas.pc_cycles` |
| [PCNetworkGluing](ZhukCSP/PCNetworkGluing.lean) | 72 | `separate_covered`, `pc_allRows` |
| [Theorem86](ZhukCSP/Theorem86.lean) | 80 | `ProjectedColumns.pc_linked`, `MinimalDomainStep.pc_irreducible`, `zhuk_8_6` |

**The rank arguments and Section 9**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [MinimalHistory](ZhukCSP/MinimalHistory.lean) | 54 | `MinimalHistory.inside`, `Inside.table_closed`, `MinimalHistory.inherits`, `MinimalHistory.toPrefix` |
| [StrategyRankDescent](ZhukCSP/StrategyRankDescent.lean) | 45 | `mem_rawDomain`, `shapeRank_strict_of_shared_drop` |
| [RankedSafeRestriction](ZhukCSP/RankedSafeRestriction.lean) | 73 | `Inside.inducedBy`, `MinimalDomainStep.solutions_subdirect`, `MinimalDomainStep.stage_inside` |
| [MinimalShapeDrop](ZhukCSP/MinimalShapeDrop.lean) | 56 | `domainBlock_preimage_onto`, `MinimalDomainStep.strict_rank` |
| [MinimalCoverStages](ZhukCSP/MinimalCoverStages.lean) | 69 | `stage_inducedBy`, `restricted_rank_lt` |
| [RankedKeySubnetworks](ZhukCSP/RankedKeySubnetworks.lean) | 53 | `ExpandedCover.solutions_subdirect`, `CopyFormula.restricted_eq`, `separating_key_subnetworks_below` |
| [NonlinearCaseDescent](ZhukCSP/NonlinearCaseDescent.lean) | 53 | `case_one_joint_step`, `singleton_boundary_extension` |
| [AffineStrategyDomains](ZhukCSP/AffineStrategyDomains.lean) | 72 | `OneConsistent.of_same_columns`, `exterior_linear_box` |
| [AffineJointStep](ZhukCSP/AffineJointStep.lean) | 61 | `case_two_joint_step` |
| [StrategyAlternatives](ZhukCSP/StrategyAlternatives.lean) | 53 | `exclusions_of_no_choice`, `proper_class_of_no_choice` |
| [CornerWeakening](ZhukCSP/CornerWeakening.lean) | 52 | `Table.corner_closed`, `Table.corner_valid`, `Table.corner_witness` |
| [CrucialRowDescent](ZhukCSP/CrucialRowDescent.lean) | 59 | `Prefix.snoc`, `MinimalHistory.snoc`, `crucial_row_linear` |
| [RankedCornerDescent](ZhukCSP/RankedCornerDescent.lean) | 78 | `crucial_row_nonlinear`, `single_table_corner_descent` |
| [CrucialRectangularity](ZhukCSP/CrucialRectangularity.lean) | 64 | `crucial_row_rectangular_of_ranked_safety`, `zhuk_9_8_of_ranked_safety` |

The index includes every theorem introduced in Phase 7. The audit also prints several definitions and data structures that occur in their statements. [Audit declarations](Audit.lean) · [Serial build and kernel reports](build/phase7-audit.log)

## Phase 8. Three-copy subnetworks and incidence restrictions

The serial build and audit passed in **420.9 seconds**. All **261 modules** have fresh compiled objects. The library has **20,380 Lean lines** including the umbrella, with **1,037 named theorems and lemmas**. Phase 8 added **42 modules and 126 named theorems**. Each new module compiled in 1.28–8.93 seconds. The audit returned **1,147 distinct axiom reports**, including all 126 new theorems. Of those theorems, 118 use all three permitted axioms, two use `propext` and `Quot.sound`, and six use none. The full transcript contains zero warnings or errors. A separate scan of the package and audit sources, including comments, found zero matches for the seven forbidden tokens. [Audit declarations](Audit.lean) · [Per-declaration transcript](build/phase8-audit.log)

### What the induction can use

| Result | Kernel-checked scope | Remaining hypothesis for the general induction |
|---|---|---|
| 9.9 | Literal replacement of an arbitrary finite interior with three independent copies, including private variables. The joint strategy reaches singleton gluing. Binary absorption uses subdirectness of the interior solution set. | At a reachable central or eligible PC step outside the available rank, two reduced pins must be realized in a single parent interior solution. |
| 9.5 | A finite family of literal covering formulas with separate private witnesses, subdirect boundary relations, key tuples, and rectangularity at every cut. The exterior has no common solution with the family. | For general domains this construction calls 9.7 up through `replacementRank` of the terminal domains. The ordinary smaller-rank hypothesis suffices for the reductions specified below. |
| 8.13 and 8.14 | Shared tails commute with binary-absorbing and central restrictions under the reduced projection and rectangularity hypotheses. The linear equality in 8.14 holds with a prime-kernel tag on every hidden coordinate. Both results have actual CSP-table versions. | The PC case of the nonlinear incidence trace in 8.13 remains open. |
| 9.13, Case 2 | The auxiliary formula, the first copied row whose weakening restores satisfiability, its normalized optimal bridge, and the equivalence for the joined split anchor. The class-coverage and prime-labelled absorbing cases of deleting the congruence are checked. | Obtain a reduced split-row witness at the selected incidence in general, and supply the original and restored boundary assignments and bridge projections for both interfaces. |
| 9.11, 9.12, 9.14, 9.6 and 9.7 | The new incidence proofs give inputs to 9.11 and the key-subconstraint bridge construction. Earlier shared-variable and finite cover-history theorems remain available. | The general T2/T3 preservation and incidence characteristic comparisons, selection of the crucial component, and its linked lifting still precede closure of the simultaneous induction. |

**The rank in 9.9.** The exterior has a coordinate-minimal history. Its rank is at most its initial rank. The interior has a separate history whose private affine domains are the exact projections of the constrained row relation. The recursion itself terminates because the finite set of variable–value pairs strictly decreases. Each appeal to 9.7 also needs a bound on the distinct-domain `shapeRank`. For any chosen central or PC reduction, pairwise feasibility in the full interior solution relation suffices. In the binary case individual subdirect witnesses already suffice. [Joint descent](ZhukCSP/JointCornerIteration.lean) · [Interior feasibility](ZhukCSP/InteriorBoxWitnesses.lean) · [Literal replacement](ZhukCSP/SubnetworkReplacement.lean)

For the terminal domains `D`, the uniform bound `replacementRank D` is the maximum of two ranks. The first is `shapeRank (domainShapes D)`. The second applies `shapeRank` to all distinct nonsingleton subsets of the fibers of `D`. Both ranks are independent of the number of private copies. An onto homomorphism of domain algebras permits a different presentation of the tables and their reduction. All singleton coordinates can use one live nonsingleton carrier when such a carrier exists. More generally, if a starting shape survives and its current algebra maps onto each descendant at variables that started with that shape, the presentation has at most the ordinary starting rank. Only histories reaching the out-of-range call need this property. [Surjective presentations](ZhukCSP/SurjectiveDomainReduction.lean) · [Rank bound](ZhukCSP/NonsingletonRankBudget.lean) · [Retained domains](ZhukCSP/RetainedInteriorReduction.lean)

Over the affine plane $A=\mathbb F_2^2$, take an exposed variable $x$, two private variables $u,v$, and the single equation $u_1=x_1$. All three domains initially equal $A$. Pinning $x=0$ leaves the line $u_1=0$ at $u$ and all of $A$ at $v$. These are both nonsingletons. Their combined distinct-domain rank strictly exceeds the starting rank. The Lean example checks the heap closure, exact projections and strict inequality. This rules out a general proof by monotonicity of raw private shapes. [Private affine projection](ZhukCSP/PrivateAffineProjection.lean)

**Ordinary ranked cases.** For 9.9, 9.7 through the starting rank suffices if every terminal fiber has at most two elements, or if the initial fibers of this replacement are pairwise distinct as raw sets. For 9.5, strictly smaller-rank safety suffices when some parent fiber is larger than every terminal fiber. This includes a proper minimal step from a common parent shape of any cardinality. A proper minimal step to fibers of at most two elements also suffices for 9.5. A separate theorem gives the entire rectangular key family when a common term is Mal'tsev on the exposed sorts. The compatible operations at private sorts may be arbitrary. [Ranked cases](ZhukCSP/RankedSubnetworkCases.lean) · [Distinct shapes](ZhukCSP/ReplacementRankBounds.lean) · [Term identities on the boundary](ZhukCSP/MaltsevBoundary.lean)

**Incidence traces.** For binary absorption and centers, an absorption term for the full box interpolates between two rows with the same exposed tail. Each edge of the resulting chain belongs to the reduced shared-tail relation, and rectangularity gives a common reduced tail for the endpoints. For 8.14 the parent formula exposes the other boundary values together with one prime-kernel class tag per private variable. Four evaluations of the same three-input minor give two reduced shared-tail edges. The intermediate anchor agrees in both, and rectangularity joins the edges. The table theorem assumes subdirectness of the reduced solution set. Given a minimal reduction and a subdirect parent, the project’s 8.5 theorem supplies that premise as soon as a reduced solution exists. [Absorbing trace](ZhukCSP/AbsorbingIncidenceRestriction.lean) · [Linear trace](ZhukCSP/LinearIncidenceRestriction.lean) · [Zhuk, §§8.2 and 9.2](https://arxiv.org/pdf/1704.01914)

**The 9.13 crossing argument.** The auxiliary formula has three assignments agreeing on unmarked variables and a fresh middle value at every marked outside incidence. With all copied component rows exact, any witness restores an original reduced assignment. A solution of the actual T3 network gives a witness after all marked copied rows have been weakened. Finite descent then isolates the first changed row, which every newly feasible assignment violates. For its split formula, the congruence on the two new bridge values recovers exactly the preceding unsatisfiable formula. Deleting it gives a reduced solution when the necessary incidence classes meet the anchor block. A full-diagonal self-bridge discharges this condition for an absorbing block by fixing the second endpoint and lifting the zero prime label. Without that extra bridge, a covered tuple always has a representative with the correct tail in the parent domain. [Copied formula](ZhukCSP/CopiedComponentFormula.lean) · [First weakening](ZhukCSP/FirstCopiedWeakening.lean) · [Split anchor](ZhukCSP/SplitCopiedAnchor.lean) · [Prime-label argument](ZhukCSP/PrimeAnchorFibres.lean)

The selected 9.5 family yields a single member with both one-coordinate defects once the rejected diagonal satisfies the exterior and the two repaired boundary tuples extend in the original subnetwork. The key tuple aligns the two repairs on one middle tuple. The algebraic part of 8.23 constructs a bridge over the entire parent binary projection from the two incidence traces, endpoint stability, and a common lift of the middle coordinates. A return bridge covering the reversed projection then gives adjacency by subdirectness. The witnesses required to apply these results to each interface of the selected crucial network remain open. [Coordinate switch](ZhukCSP/OutsideIncidenceSwitch.lean) · [Key-incidence bridge](ZhukCSP/KeyIncidenceBridge.lean) · [Return bridge](ZhukCSP/KeyAnchorRepairs.lean)

### Phase 8 theorem index

**Three-copy replacement and rank bounds**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [StrategyVariableDomains](ZhukCSP/StrategyVariableDomains.lean) | 58 | `mem_variableDomains`, `onVars_induced`, `Inside.onVars`, `MinimalHistory.onVars`, `onVars_rank_le`, `MinimalDomainStep.rank_le` |
| [ExteriorStrategy](ZhukCSP/ExteriorStrategy.lean) | 73 | `scope_solution_iff`, `scope_compatible`, `exterior_class_domains` |
| [InteriorBoxWitnesses](ZhukCSP/InteriorBoxWitnesses.lean) | 75 | `solution_pairHits`, `subdirect_binary_hit`, `subdirect_nonlinear_hit` |
| [ScopedNonlinearReduction](ZhukCSP/ScopedNonlinearReduction.lean) | 61 | `onVars_pcStage`, `scope_reduction`, `scope_safe_restrict` |
| [ScopedJointStep](ZhukCSP/ScopedJointStep.lean) | 77 | `sum_reduction_left`, `sum_reduction_right`, `interior_ranked_hit`, `joint_nonlinear_scoped` |
| [JointStrategyHistory](ZhukCSP/JointStrategyHistory.lean) | 72 | `ProjectedPrefix.snoc`, `MinimalHistory.rank_le`, `JointHistory.start`, `JointHistory.snoc`, `JointHistory.exterior_rank`, `JointHistory.glue` |
| [JointCornerIteration](ZhukCSP/JointCornerIteration.lean) | 68 | `joint_corner_descent` |
| [InteriorRankBounds](ZhukCSP/InteriorRankBounds.lean) | 52 | `shapeRank_le_variableRank`, `variableRank_mono`, `variableRank_eq_shapeRank`, `interior_pairs_of_variable_rank`, `interior_pairs_of_distinct` |
| [RenamedStrategyNetworks](ZhukCSP/RenamedStrategyNetworks.lean) | 74 | `compatible`, `oneOn`, `liftPrefix` |
| [LiteralThreeCopy](ZhukCSP/LiteralThreeCopy.lean) | 73 | `parent_original`, `parent_copy`, `exterior_columns`, `interior_columns`, `restore` |
| [LiteralCornerWitness](ZhukCSP/LiteralCornerWitness.lean) | 66 | `read_original`, `parent_read`, `read_exterior`, `exterior_corner` |
| [SubnetworkReplacement](ZhukCSP/SubnetworkReplacement.lean) | 69 | `copy_solution`, `replacement_of_interior_pairs` |
| [ReplacementRankBounds](ZhukCSP/ReplacementRankBounds.lean) | 87 | `shapeRank_mono`, `mem_subdomainShapes`, `shapeRank_le_subdomains`, `subdomainShapes_below_lost`, `replacement_of_subdomain_safety`, `replacement_of_distinct_domains` |
| [SurjectiveDomainTables](ZhukCSP/SurjectiveDomainTables.lean) | 62 | `section_through`, `mem_table`, `compatible`, `subdirect` |
| [SurjectiveDomainReduction](ZhukCSP/SurjectiveDomainReduction.lean) | 81 | `mem_box`, `oneConsistent`, `reduction`, `ranked_hit` |
| [SingletonRankCompression](ZhukCSP/SingletonRankCompression.lean) | 66 | `subdirect_hit_of_nonsingleton_shapes` |
| [NonsingletonRankBudget](ZhukCSP/NonsingletonRankBudget.lean) | 86 | `replacementRank_le_all`, `replacementRank_eq_of_at_most_two`, `subdomainShapes_onVars`, `replacementRank_onVars`, `interior_pairs_of_nonsingleton_budget`, `CornerNetwork.replacement_of_rank_budget` |
| [RetainedDomainShapes](ZhukCSP/RetainedDomainShapes.lean) | 73 | `shapeRank_le_of_larger_lost`, `retained_presentation` |
| [RetainedInteriorReduction](ZhukCSP/RetainedInteriorReduction.lean) | 30 | `interior_pairs_of_retained` |
| [PrivateAffineProjection](ZhukCSP/PrivateAffineProjection.lean) | 90 | `rows_heap_closed`, `pinned_mem`, `raw_pinned`, `line_nontrivial_proper`, `shape_membership`, `nonsingleton_projection_rank_grows` |

**All cuts in the separating family**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [CopyFamilyWitnesses](ZhukCSP/CopyFamilyWitnesses.lean) | 51 | `atRow_parent`, `defines_iff_aux` |
| [FreshCornerAssignments](ZhukCSP/FreshCornerAssignments.lean) | 49 | `replaced_of_corners`, `replaced_of_corner` |
| [SeparatedCopyFamily](ZhukCSP/SeparatedCopyFamily.lean) | 57 | `outer_aux`, `parent_chosen` |
| [CopyFamilySolutions](ZhukCSP/CopyFamilySolutions.lean) | 63 | `chosen_boundary`, `others_satisfied`, `realize_others` |
| [CopyFamilyCuts](ZhukCSP/CopyFamilyCuts.lean) | 46 | `public_splice`, `lift_corner`, `extract_family` |
| [FamilyCutRepair](ZhukCSP/FamilyCutRepair.lean) | 56 | `repair_family_cut` |
| [RectangularKeyFamily](ZhukCSP/RectangularKeyFamily.lean) | 75 | `rectangular_key_family_of_subdomain_safety`, `rectangular_key_family_below_lost_domain` |
| [RankedSubnetworkCases](ZhukCSP/RankedSubnetworkCases.lean) | 63 | `CornerNetwork.ranked_replacement_at_most_two`, `StrategyStage.MinimalDomainStep.smaller_of_common_shape`, `ranked_rectangular_key_family` |
| [MaltsevBoundary](ZhukCSP/MaltsevBoundary.lean) | 55 | `corner_eq_of_boundary_term`, `rectangular_key_family_of_boundary_term` |

**Auxiliary formula, incidence traces and bridges**

| Module | Lines | Audited theorem declarations |
|---|---:|---|
| [CopiedComponentFormula](ZhukCSP/CopiedComponentFormula.lean) | 75 | `CopiedComponentFormula.restore`, `copiedComponent_of_t3` |
| [FirstCopiedWeakening](ZhukCSP/FirstCopiedWeakening.lean) | 57 | `CopiedComponentFormula.restoreRow`, `first_copied_weakening` |
| [OptimalAnchorBridge](ZhukCSP/OptimalAnchorBridge.lean) | 53 | `anchor_diagonal`, `anchor_identical`, `exists_optimal_anchor` |
| [AnchorShadow](ZhukCSP/AnchorShadow.lean) | 53 | `RectangularIncidences.shadow_anchor`, `RectangularIncidences.shadow_anchor_in_box` |
| [SplitCopiedAnchor](ZhukCSP/SplitCopiedAnchor.lean) | 71 | `split_copied_joined_iff`, `split_copied_after_delete` |
| [PrimeAnchorFibres](ZhukCSP/PrimeAnchorFibres.lean) | 49 | `PrimeBridgeLabel.anchor_representative`, `split_copied_delete_of_absorption` |
| [AbsorbingSharedRows](ZhukCSP/AbsorbingSharedRows.lean) | 48 | `absorption_shared_edge` |
| [AbsorbingIncidenceRestriction](ZhukCSP/AbsorbingIncidenceRestriction.lean) | 61 | `shared_restrict_absorbing`, `absorbing_central_incidence_network` |
| [LinearSharedRows](ZhukCSP/LinearSharedRows.lean) | 58 | `mix_mem`, `heap_diag`, `kernel_mix_right`, `kernel_mix_left`, `shared_tagged_iff` |
| [LinearIncidenceRestriction](ZhukCSP/LinearIncidenceRestriction.lean) | 68 | `zhuk_8_14`, `linear_incidence_network` |
| [KeyAnchorRepairs](ZhukCSP/KeyAnchorRepairs.lean) | 57 | `KeyTuple.repairs_at`, `kernel_of_omitted_star`, `kernel_of_reduced_star`, `adjacent_of_return_bridges` |
| [KeyIncidenceBridge](ZhukCSP/KeyIncidenceBridge.lean) | 72 | `repaired_corner`, `bridge_of_key_incidence_traces` |
| [OutsideIncidenceSwitch](ZhukCSP/OutsideIncidenceSwitch.lean) | 53 | `first_coordinate_switch`, `RectangularKeyFamily.outside_switch` |

## Phase 9. Strong subuniverses and crucial instances in the simplified proof

The development now follows Sections 2, 3 and 5 of the 2024 manuscript. Its CSP algebras have a single special weak near-unanimity operation of common arity. No result here needs an XY-symmetric operation. A dividing step on a current parent $B$ records a congruence of the **original** algebra $A$, a star containing $B^2$, its BA- and center-free image of $B$, and a single class intersected with $B$. An MT step is a nonempty intersection of finitely many blocks of type T. Inclusion-minimality is a separate condition. In §2.2, S-free excludes a proper inhabited subuniverse that is **simultaneously** binary absorbing and central. The stronger `BACFree` excludes each type individually. For a nontrivial BA- and center-free quotient with full equality star, Lean identifies the PC congruence type with polynomial completeness and the linear type with a prime-field sum. [Definitions](ZhukCSP/StrongSubalgebras.lean) · [Factor types](ZhukCSP/FullStarFactors.lean) · [Zhuk, §2.2](https://arxiv.org/html/2404.01080v2#S2.SS2)

### Two auxiliary statements that need different hypotheses

**Lemma 19, binary absorption.** Take the Boolean operation $w(a,b,c,d)=(a\wedge b)\vee(c\wedge d)$. Its binary terms include meet and join. The table $R(p,a,b)$ defined by $p=(a,b)$ is compatible and subdirect. The pins $a=0$ and $b=1$ are separately binary absorbing. Their projection on $p$ is the singleton $\{(0,1)\}$. A binary term absorbing that singleton in the product would take different Boolean values on the same ordered pair of inputs, by swapping the exceptional input and the two coordinates. Lean proves the impossibility. A common binary witness suffices for the binary projection claim. With independently chosen witnesses a finite product still gives absorption of some arity, which suffices for the prime-label argument of 41(2). [Counterexample](ZhukCSP/BinaryProjectionExample.lean) · [Projection and absorption](ZhukCSP/CentralBoxes.lean) · [Zhuk, §2.3](https://arxiv.org/html/2404.01080v2#S2.SS3)

**Lemma 34(p), connectedness.** Consider the single rectangular constraint $x_0=x_1\ \wedge\ x_2=x_3$. The constraint adjacency graph has one vertex. A walk from a variable to the other equality pair and back joins either value at its starting variable. A five-ary Boolean special near-unanimity operation makes equality irreducible at every incidence and rules out every prime label. Its negation section forces the equality star to be full. A constant section would carry an off-diagonal pair's nonzero label to a diagonal pair with the same label. Lean checks connectedness, linkedness, cycle consistency, irreducibility and subdirect solutions for this instance. In crucial rows the tuple from the simultaneous weakening has a repair at every essential column. Two such repairs supply the corner for 33, restoring the internal bridges needed for 34. This argument applies to a crucial cover even when only a subinstance is linked and connected. [Counterexample](ZhukCSP/ConnectedRowExample.lean) · [Prime-label obstruction](ZhukCSP/BooleanIncidenceLabel.lean) · [Repair at a crucial row](ZhukCSP/CriticalRowBridges.lean) · [Zhuk, §3.2](https://arxiv.org/html/2404.01080v2#S3.SS2)

Both counterexamples concern auxiliary statements. The §3.3–3.4 conclusions remain open in the formalization. The Phase 8 affine example continues to establish the strict increase of the raw private-projection rank in the earlier construction. [Private affine projection](ZhukCSP/PrivateAffineProjection.lean)

### Sections 2 and 5

| Number | Kernel-checked scope | Remaining general case |
|---|---|---|
| 6 and 11 | A geometric center absorbs with a ternary term. Every full-star linear congruence on a finite special-WNU algebra gives a quotient isomorphic to a prime field with the arity-wise sum. Lemma 11 uses the single full-star block's vector-space chart and simplicity. It requires no exclusion of BA or centers. | Both results are available for the CSP signature. |
| 13 | A proper next block at the root, at any nontrivial ordinarily absorbing parent, after every BA/C/S history, or whenever the current parent has a proper BA or center. The dividing congruence obtained in these results lives on the original algebra. | A BA- and center-free parent reached through earlier dividing steps. |
| 14 | All backward clauses (b, bt, bm) and the forward local clause (fs). A forward dividing step retains its type when the kernel of the map lies in its dividing congruence. | Forward (f, ft, fm) through unrestricted global dividing factors. |
| 15 | Quotient transport (s) for BA, C and S. A dividing step descends strictly under the compatible-kernel condition of 14. | Unrestricted forward quotient histories and MT images. |
| 16 | Both directions of (t) for saturated local steps. Pullback transports mixed histories and dividing steps. | The forward-image direction for arbitrary saturated mixed histories and dividing steps. |
| 17 | Local saturations give equality or a step. The strict conclusion (e) holds for dividing steps with $\delta\subseteq\sigma$. Saturating a strict local BA step by its universal tag can give equality, even though the containment holds. | Unrestricted (f,t) for dividing factors. The local example precludes a strict (e) for every universally tagged local step. |
| 18 | Box restriction and its coordinate image in (r,r1,b,b1) for interleaved BA/C histories, allowing different witnesses on different coordinates. | Arbitrary strong histories and the MT projection clauses (m,m1). |
| 19 | Central projection on the original image, binary projection with a common witnessing term, and ordinary absorption for independent terms. | The printed binary conclusion fails in the subdirect example above. An arbitrary original projection also need not fill its ambient sort. |
| 20 | Nonempty intersections and traces of BA/C histories. A simultaneous BA and center pin survives every strong history under its parent. | Intersections of two arbitrary mixed histories and type transport of a general dividing step. |
| 21 and 22 | A minimal obstruction of all central pins has size two. A minimal obstruction cannot contain both a BA and a C pin when the other pins are closed. At the root, PC pins are jointly feasible whenever all pairs are feasible. Infeasible root MPC pins isolate two incompatible factors on distinct variables. A root PC factor and a prime linear factor have full subdirect product. | Classification for arbitrary relative strong parents, including the congruence and bridge conclusions in the all-linear case and the identification of relative PC pairs. |
| 64 and 70 | A subuniverse that is both a BA and a center meets every descendant in any mixed strong chain (64). Linked proper subdirect binary relations force a BA or a center in a factor (70, in the common special-WNU signature). | These two statements are available throughout the §3 development. |
| 78(d,s) | Both clauses hold for any dividing parent when the independent intersecting history consists of BA/C steps. Every class is then represented. For every dividing congruence at the root the singleton-or-full alternative holds along **all** mixed histories. For a full-star linear congruence the same alternative holds after intersecting arbitrary closed parents. | The cardinality alternative in a proper parent for arbitrary dividing histories, the ambient containment in the singleton case, and (s) for independent mixed histories. |

For 13 the proof takes a maximal ambient congruence that still separates two parent values. For an absorbing parent, absorption moves a reflexive compatible path into that parent. For a sequence containing S-steps, 64 produces an absorbing subuniverse containing the S-free endpoint at every step. These facts give the required star and irreducibility in the ambient algebra. [Ambient paths](ZhukCSP/ReflexiveAbsorptionPaths.lean) · [Dividing parents](ZhukCSP/LocalDividingParents.lean) · [Lemma 64](ZhukCSP/SimultaneousTraces.lean) · [Lemma 70](ZhukCSP/LinkedFreeRelations.lean)

The 2024 type definitions reuse the earlier four-type theorem on free simple quotients. The PC graph case of 38 uses binary rectangularity and the pairwise realization theorem for PC factors. The occurrence trees in 35 supply simultaneous assignments used to extend a root PC pin in 37. In the prime-incidence arguments for 41 and 44, path bridges give a full-diagonal self-bridge, its label gives a compatible relaxation, and taking the fibre at zero recovers the original solutions. [Four types](ZhukCSP/FourTypes.lean) · [PC pair realization](ZhukCSP/PCStrategyPairs.lean) · [Occurrence trees](ZhukCSP/SupportTrees.lean) · [Self-bridge labels](ZhukCSP/SelfBridgeLabel.lean) · [Parameter fibres](ZhukCSP/ParameterFibres.lean)

### Section 3

| Number | Kernel-checked scope | Remaining general case |
|---|---|---|
| 31 | Minimal MT blocks are the common classes of their elements. A reduced table is empty or 1-consistency holds if the inhabited projections have type MT. This conclusion follows directly when the dividing congruences separate the elements of every parent. | Obtain the general projection type from 18(m1). |
| 32 | Irreducibility at each essential incidence of a 1-consistent rectangular crucial row, using its actual weakened assignment. Crucial constraints in §3.1 exclude dummy columns. | The essential-coordinate qualification is explicit in the Lean statement. |
| 33 | Full endpoint bridge, including equality of its diagonal with the two-coordinate projection. Only the two endpoints need rectangularity. | Proved. |
| 34 | (a), (b) and (p) given internal row bridges. Essential critical rows supply these bridges, including in a linked connected subinstance of a larger crucial instance. | Printed (p) has the counterexample above. General connected rows cannot supply the missing-corner premise of 33. |
| 35 | Every maximal 1-consistent reduction of a finite closed box has one literal occurrence tree for each variable, including empty fibres. Separate proofs cover maximality among all restrictions and among algebraic restrictions. | Proved. |
| 36 | The tree projection remains strongly below its upper box along BA/C histories with heterogeneous witnessing terms. | Relative histories with other strong types need general 18(r1). |
| 37 | BA pin extension on every inhabited 1-consistent parent. Central extension when the parent's closed walks meet the pin, in particular on a cycle-consistent parent. A PC pin on an original domain extends to an inhabited closed 1-consistent reduction. If all root domains are BA- and center-free there is a PC strategy in the clone formulation. | Supply the loop or projection argument on general relative parents and the MPC typing under S-freeness alone. |
| 38 | On a subdirect root table, a crucial obstruction to MPC pins is exactly the inverse image of a bijection between two distinct PC factors. All other variables are dummy. A crucial row missing a fibre of a compatible linear read of squarefree exponent is exactly one prime equation. | Dividing and mixed relative parents and the general full-star and incidence-type conclusions. |
| 39 | The finite separation used to isolate the last incompatible pin and the prime-incidence contradiction for ordinary absorbing pins are available. | Identify the type of the last pin and construct a bridge whose diagonal contains the required solution projection. |
| 40 | Maximality of a feasible subset of pins reduces the contradiction to the single-pin assertion in 39. A perfect linear incidence directly handles BA/C through absorption. | The general linear-row contradiction, including S-steps. |
| 41 | The linked-subinstance contradiction in (2), assuming (1c) for the crucial weakening. It works for arbitrary absorbing children with independently chosen terms. The natural-valued mass and the two-part induction principle are proved. | The structural assertion (1a), the construction of the (1b)/(1c) alternative and the (1b) safety branch using 40. The mass principle alone does not prove these steps. |
| 42 | Maximal proper spectra of compatible expanded covers, monotonicity under further covering, and zero-label lifting for one shared PC class on every copy. | Produce the covering and the enlargement that realizes a missing class, with the needed labelled-fibre coverage. |
| 43 | An inhabited pin in a nonlinked variable component of an irreducible instance preserves satisfiability, even in the presence of other components. | Linked components for BA, C and PC on general instances. |
| 44 | The exact intersection of congruences in (4) equals `primeKernel`. The quotient in (5) is realized as an additive subgroup of a finite product of prime fields. With this quotient, an empty row in a parameter fibre yields an empty parameter set or one surjective prime equation. The connected, linked original-instance case follows from (7) and a row incidence. At a given perfect linear incidence the zero-fibre calculation is general. | Establish the general 31 alternative and, in the 1-consistent (1c) case of 41, extract a perfect incidence of an **original** row from the cover. |

The proof of 11 transports the invariant difference relation to a vector space. The special WNU becomes the sum, so projection onto any separating vector coordinate is a surjective homomorphism. Simplicity makes its kernel trivial. In 44 a finite family of such coordinates separates the classes of the intersection of all full-star linear congruences. Translating their labels at one chosen origin makes their joint image an additive subgroup and gives an explicit bijection from the quotient. This also covers a domain with trivial linear quotient. [Full-star linearity](ZhukCSP/FullStarLinearity.lean) · [Exact intersection](ZhukCSP/FullLinearQuotients.lean) · [Quotient coordinates](ZhukCSP/LinearQuotientCoordinates.lean)

The linear-row proof separates a point outside the coset of row labels by a prime character. Its inverse image is a compatible weakening. A tuple satisfying all strict weakenings forces the row to equal that inverse image. Composing the character with the parameter map gives the full set of solutions once a weakened assignment is available at each parameter. The field may vary by coordinate. The parameter map may have a kernel and a nonzero constant term. The proof writes any homomorphism of idempotent sums as a translation of an additive homomorphism. Both the empty-row and the connected conclusions are stated on the quotient from (4)–(5), with the coordinate construction above available for every choice of origins. [Row equation](ZhukCSP/AffineRowSeparation.lean) · [Original quotients](ZhukCSP/FullLinearParameterFibres.lean) · [Translated parameter maps](ZhukCSP/TranslatedParameterFibres.lean) · [Zhuk, §3.4](https://arxiv.org/html/2404.01080v2#S3.SS4)

The 2020 Theorem 5.7 and the 2024 Theorem 44 describe the set of liftable parameters. The earlier 9.15 additionally specifies a constraint of the original instance and a compatible relation with a prime label whose zero fibre recovers that constraint and whose full projection strictly enlarges it. The prime-incidence construction supplies a label in the cases recorded above. Both the general original-row certificate and the general parameter conclusion remain open. [Prime occurrence construction](ZhukCSP/PrimeOccurrenceRelaxation.lean) · [Zhuk, 2020 author manuscript, Theorems 5.7 and 9.15](https://arxiv.org/pdf/1704.01914v11)

For 41 the mass is the sum of the current domain cardinalities over **variables**. A weakening with an injective variable map strictly decreases mass if a single parent variable–value pair is lost. The structural step may apply safety at the current mass after the safety step at that mass has been proved. The proof of the linked-cover contradiction constructs its label and weakened assignments on the cover itself. General 41 still requires a construction of that cover. [Mass and induction](ZhukCSP/WeakeningMeasure.lean) · [Crucial-cover contradiction](ZhukCSP/CoverPrimeRestriction.lean) · [Zhuk, §3.3](https://arxiv.org/html/2404.01080v2#S3.SS3)

**Phase 9 handoff, resolved in Phase 10.** In §5.3, Lemma 78(d), take a **proper** strong descendant $B$, an independent mixed strong descendant $C$ with nonempty intersection, and a dividing congruence $\delta$ for $B$. Prove that $(B\cap C)/\delta$ is a singleton or all of $B/\delta$ for arbitrary dividing steps on both histories. In the singleton case the intersection of the congruences used by the two histories must be contained in $\delta$. Clause 78(s) requires a simultaneous BA and center in $B$ to meet $C$. For a dividing congruence at the root, the proof of the cardinality alternative tracks the image at each step. At a dividing step a subdirect relation joins two factors. Simplicity on one side and freeness on both force singleton fibres or a full product. At a proper parent, restriction to the intersection can also change the image on the other side. Controlling that second image is the missing step. Lemmas 90–91 then transport common neighbours and links inside the two strong parents, as needed for general 13 and forward factorization. [Independent BA/C traces](ZhukCSP/DividingIntersections.lean) · [Mixed histories at the root](ZhukCSP/SimpleFactorTraces.lean) · [Maximal ambient congruence](ZhukCSP/RelativeDividingFactors.lean) · [Zhuk, §5.3](https://arxiv.org/html/2404.01080v2#S5.SS3) · [Zhuk, §5.6](https://arxiv.org/html/2404.01080v2#S5.SS6)

### Phase 9 theorem index

The 60 new modules contain 4,134 Lean lines and 232 named theorems. The package contains 321 modules including the umbrella, 24,529 Lean lines and 1,269 named theorems and lemmas. The serial build and audit passed in 444.21 seconds with zero warnings and zero errors. Each new module compiled in 0.87–3.06 seconds. All 321 compiled objects are fresh, and the umbrella reaches every module. An independent raw scan of the Lean sources, including comments, found zero matches for the seven forbidden tokens. [Serial kernel transcript](build/phase9-audit.log)

The audit returned 1,466 distinct reports, including all 319 new public declarations. Among the 232 new theorems, 225 use all three permitted axioms, three use only `propext` and `Quot.sound`, one uses only `propext`, and three use none. The index gives the names within the `ZhukCSP.Simplified` namespace. [Audit declarations](Audit.lean) · [Per-declaration kernel output](build/phase9-audit.log)

<details>
<summary>All 60 new modules and their 232 named theorems</summary>

**Strong subuniverses, quotient types and transport**

| Module | Lean lines | Theorem declarations |
|---|---:|---|
| [GeometricCenters](ZhukCSP/GeometricCenters.lean) | 58 | `central_of_relational`, `central_universe`, `generated_map`, `central_preimage`, `central_intersection` |
| [CentralImages](ZhukCSP/CentralImages.lean) | 74 | `image_closed`, `cross_avoids_subalgebra`, `central_image` |
| [DividingCongruences](ZhukCSP/DividingCongruences.lean) | 64 | `factor_kernel_iff`, `dividing_classification` |
| [StrongSubalgebras](ZhukCSP/StrongSubalgebras.lean) | 95 | `Subalg.ext`, `BACFree.sFree`, `Strong.subset`, `Strong.trans`, `MultiStep.refl` |
| [GlobalCongruenceStars](ZhukCSP/GlobalCongruenceStars.lean) | 61 | `extension_image`, `extension_preimage`, `star_pull_iff`, `irreducible_pull_iff`, `Factor.star_iff`, `Factor.irreducible_iff` |
| [StrongHomomorphisms](ZhukCSP/StrongHomomorphisms.lean) | 83 | `LocalType.pull`, `LocalType.map`, `Factor.image_pull`, `stepAt_pull`, `strong_pull`, `multi_pull`, `local_step_image` |
| [CompatibleFactorImages](ZhukCSP/CompatibleFactorImages.lean) | 69 | `Factor.descend_map`, `factor_step_image`, `step_image_of_kernel`, `saturation_step` |
| [SaturatedStrongSteps](ZhukCSP/SaturatedStrongSteps.lean) | 58 | `image_preimage_subalg`, `local_preimage_iff`, `factor_saturate_strict`, `local_quotient_step`, `local_saturation_can_collapse` |
| [StrongFactorSteps](ZhukCSP/StrongFactorSteps.lean) | 75 | `BACFree.image`, `BACFree.image_subalg`, `Factor.fibre_step`, `pc_full_star`, `full_star_factor` |
| [LinearFactorTypes](ZhukCSP/LinearFactorTypes.lean) | 71 | `linear_of_prime_presentation`, `linear_not_polynomially_complete` |
| [FullStarFactors](ZhukCSP/FullStarFactors.lean) | 68 | `simple_of_full_star`, `full_star_pc_iff`, `full_star_linear_iff`, `root_factor_data`, `root_pc_factor` |
| [StrongStepExistence](ZhukCSP/StrongStepExistence.lean) | 64 | `local_block_lift`, `next_of_not_free`, `next_of_dividing_factor`, `next_at_root` |

**Intersections, paths and relative dividing steps**

| Module | Lean lines | Theorem declarations |
|---|---:|---|
| [GeometricEssential](ZhukCSP/GeometricEssential.lean) | 79 | `geometric_double`, `geometric_no_essential_triple` |
| [GeometricTernary](ZhukCSP/GeometricTernary.lean) | 53 | `geometric_ternary_absorbs` |
| [CentralBoxes](ZhukCSP/CentralBoxes.lean) | 67 | `central_box`, `central_projection`, `common_binary_projection`, `absorbing_projection`, `binary_meets_central` |
| [CentralObstructions](ZhukCSP/CentralObstructions.lean) | 88 | `geometric_common_ternary`, `geometric_pairwise_intersection`, `minimal_central_pair`, `mixed_pins_intersect` |
| [BinaryProjectionExample](ZhukCSP/BinaryProjectionExample.lean) | 70 | `BinaryProjectionExample.special`, `BinaryProjectionExample.point_absorbs`, `BinaryProjectionExample.corners_not_binary`, `BinaryProjectionExample.row_closed`, `BinaryProjectionExample.row_subdirect`, `BinaryProjectionExample.independent_binary_projection` |
| [LinkedFreeRelations](ZhukCSP/LinkedFreeRelations.lean) | 55 | `BACFree.relational`, `linked_full_of_free`, `linked_not_both_free`, `reflexive_image_full` |
| [ReflexiveAbsorptionPaths](ZhukCSP/ReflexiveAbsorptionPaths.lean) | 89 | `map_eqv_path`, `path_inside_absorber`, `ambient_absorption`, `AbsorptionChain.absorbs`, `eqv_iff_overlap` |
| [RelativeDividingFactors](ZhukCSP/RelativeDividingFactors.lean) | 76 | `maximal_separating_congruence`, `free_larger_quotient`, `dividing_above` |
| [AbsorbingDividingSteps](ZhukCSP/AbsorbingDividingSteps.lean) | 53 | `quotient_star_iff`, `typed_dividing_extension`, `next_at_absorbing_parent`, `next_after_local_history` |
| [SimultaneousTraces](ZhukCSP/SimultaneousTraces.lean) | 69 | `BothIn.restrict`, `step_meets_both`, `strong_meets_both`, `sfree_inside_both` |
| [LocalDividingParents](ZhukCSP/LocalDividingParents.lean) | 70 | `LocalHistory.strong`, `local_absorbing_part`, `absorbing_trace_inside`, `local_absorbing_envelope`, `LocalHistory.absorbs_of_sfree`, `next_after_local_steps` |
| [LocalStrongTraces](ZhukCSP/LocalStrongTraces.lean) | 80 | `AbsorptionChain.strong`, `AbsorptionChain.trans`, `AbsorptionChain.map`, `local_trace_step`, `absorption_trace` |
| [LocalStrongBoxes](ZhukCSP/LocalStrongBoxes.lean) | 64 | `local_box_chain`, `local_box_image` |
| [RootPCIntersections](ZhukCSP/RootPCIntersections.lean) | 43 | `root_pc_subuniverse`, `root_multi_pc_subuniverse`, `root_pc_pairs` |
| [DividingIntersections](ZhukCSP/DividingIntersections.lean) | 86 | `no_local_step_of_free`, `local_chain_eq_of_free`, `intersection_local_history`, `dividing_meets_local_history`, `simultaneous_meets_local_history`, `full_linear_intersection_classes` |
| [SimpleFactorTraces](ZhukCSP/SimpleFactorTraces.lean) | 74 | `dividing_image_simple`, `strong_image_simple`, `root_dividing_classes` |
| [CriticalPCFactorPairs](ZhukCSP/CriticalPCFactorPairs.lean) | 88 | `missing_pc_factor_pair`, `critical_pc_row_graph` |

**Minimal blocks, tree projections and incidences**

| Module | Lean lines | Theorem declarations |
|---|---:|---|
| [MinimalDividingClasses](ZhukCSP/MinimalDividingClasses.lean) | 78 | `parallel_factor_block`, `common_class`, `minimal_multi_iff_class` |
| [MinimalTableReductions](ZhukCSP/MinimalTableReductions.lean) | 83 | `singleton_of_separating`, `minimal_table_projection`, `separating_table_reduction` |
| [TreeReductionSteps](ZhukCSP/TreeReductionSteps.lean) | 76 | `maximal_tree_reduction`, `binary_pin_extension`, `geometric_tree_projection`, `central_pin_extension` |
| [LocalTreeHistories](ZhukCSP/LocalTreeHistories.lean) | 59 | `AbsorptionChain.clip`, `tree_closure_local_history` |
| [AlgebraicTreeReductions](ZhukCSP/AlgebraicTreeReductions.lean) | 37 | `enforce_closed_box`, `maximal_algebraic_tree_reduction` |
| [PCPinExtensions](ZhukCSP/PCPinExtensions.lean) | 69 | `root_pc_tree_pins`, `root_pc_feasible_reduction`, `root_pc_strategy` |
| [CriticalCoordinateRepairs](ZhukCSP/CriticalCoordinateRepairs.lean) | 63 | `incidence_of_equal_tail`, `update_incidence`, `forgetColumn_closed`, `forgetColumn_strict`, `critical_punctures`, `crucial_incidence_irreducible` |
| [RectangularEndpointBridge](ZhukCSP/RectangularEndpointBridge.lean) | 62 | `EndpointRelation.change_left`, `EndpointRelation.change_right`, `EndpointRelation.zhuk_33` |
| [ConnectedIncidencePaths](ZhukCSP/ConnectedIncidencePaths.lean) | 77 | `incidence_route`, `common_variable_adjacent`, `incidence_tracks_path`, `perfect_of_internal_bridges` |
| [CriticalRowBridges](ZhukCSP/CriticalRowBridges.lean) | 97 | `pairs_detect`, `pairs_flip`, `pairs_stable`, `pairs_domain`, `bridge_from_punctures`, `internal_of_critical` |
| [BooleanIncidenceLabel](ZhukCSP/BooleanIncidenceLabel.lean) | 67 | `BooleanIncidence.special`, `BooleanIncidence.equality_star`, `BooleanIncidence.equality_irreducible`, `BooleanIncidence.no_prime_label`, `BooleanIncidence.label_of_equiv` |
| [ConnectedRowExample](ZhukCSP/ConnectedRowExample.lean) | 93 | `BooleanIncidence.mate_laws`, `BooleanIncidence.op_hom`, `BooleanIncidence.op_special`, `BooleanIncidence.row_iff`, `BooleanIncidence.compatible`, `BooleanIncidence.subdirect`, `BooleanIncidence.linked`, `BooleanIncidence.fill_here`, `BooleanIncidence.fill_other`, `BooleanIncidence.shared_iff`, `BooleanIncidence.connected`, `BooleanIncidence.absent_labels`, `BooleanIncidence.connected_linked_without_label` |
| [SinglePinSeparation](ZhukCSP/SinglePinSeparation.lean) | 53 | `maximal_feasible_pins`, `linear_row_noncrucial_of_single_pin` |

**Crucial coverings, pinning and parameter equations**

| Module | Lean lines | Theorem declarations |
|---|---:|---|
| [WeakeningMeasure](ZhukCSP/WeakeningMeasure.lean) | 66 | `reductionMass_eq_card`, `weakening_mass_lt`, `proper_reduction_mass_lt`, `dropped_variable_mass_lt`, `two_part_induction` |
| [PrimeOccurrenceRelaxation](ZhukCSP/PrimeOccurrenceRelaxation.lean) | 60 | `incidence_canonical`, `prime_occurrence`, `critical_prime_incidence` |
| [Theorem41PrimeBranch](ZhukCSP/Theorem41PrimeBranch.lean) | 56 | `relative_zero_lift`, `safe_at_prime_incidence` |
| [CoverPrimeRestriction](ZhukCSP/CoverPrimeRestriction.lean) | 52 | `row_witness_of_crucial`, `all_weaker_of_cover`, `crucial_cover_excludes_linked_subinstance` |
| [Theorem42PrimeBranch](ZhukCSP/Theorem42PrimeBranch.lean) | 40 | `zero_lift_pc_class`, `pc_linear_pair` |
| [CoverClassSpectra](ZhukCSP/CoverClassSpectra.lean) | 68 | `CompatibleCover.identity_spectrum`, `CompatibleCover.spectrum_mono`, `CompatibleCover.maximal_spectrum` |
| [CopiedPCClassLifting](ZhukCSP/CopiedPCClassLifting.lean) | 38 | `zero_lift_shared_pc_class` |
| [ComponentPinRestriction](ZhukCSP/ComponentPinRestriction.lean) | 67 | `row_reachable`, `component_unfragmented`, `restore_component`, `nonlinked_component_safe` |
| [Theorem44PrimeIncidence](ZhukCSP/Theorem44PrimeIncidence.lean) | 71 | `cover_implies_split`, `parameter_set_at_prime`, `parameter_set_of_connected_critical` |
| [ConnectedParameterLifting](ZhukCSP/ConnectedParameterLifting.lean) | 58 | `parameter_fibre_crucial`, `connected_parameter_hyperplane`, `difference_label` |
| [AffineRowSeparation](ZhukCSP/AffineRowSeparation.lean) | 65 | `affine_coset_separator`, `row_image_heap`, `critical_row_equation` |
| [EmptyRowHyperplane](ZhukCSP/EmptyRowHyperplane.lean) | 72 | `prime_character_onto`, `parameters_of_local_equation`, `empty_row_hyperplane` |
| [FullStarLinearity](ZhukCSP/FullStarLinearity.lean) | 59 | `sum_of_invariant_difference`, `full_star_linear_prime` |
| [FullLinearQuotients](ZhukCSP/FullLinearQuotients.lean) | 67 | `full_linear_coordinate`, `full_linear_of_coordinate`, `full_linear_intersection`, `finite_full_linear_coordinates` |
| [LinearQuotientCoordinates](ZhukCSP/LinearQuotientCoordinates.lean) | 83 | `LinearQuotientChart.read_kernel`, `LinearQuotientChart.read_heap` |
| [FullLinearParameterFibres](ZhukCSP/FullLinearParameterFibres.lean) | 74 | `readClasses_iff`, `class_fibre_parameters`, `quotient_empty_row_hyperplane`, `quotient_connected_hyperplane` |
| [TranslatedParameterFibres](ZhukCSP/TranslatedParameterFibres.lean) | 114 | `based_chart_value`, `affine_quotient_empty_row`, `sum_hom_affine_part`, `class_sum_idem`, `sum_hom_quotient_empty_row`, `classes_hom`, `sum_hom_quotient_connected` |
| [PrimeCoordinateRows](ZhukCSP/PrimeCoordinateRows.lean) | 66 | `row_labels_hom`, `row_labels_idem`, `row_labels_killed`, `prime_coordinate_empty_row` |

</details>

## Phase 10. Relative obstructions and incidence types

The 2024 proof now has the four alternatives of Corollary 22 on arbitrary strong parents. For a crucial single constraint, Lean proves the parallelogram property for every partition and determines the type of the congruence at every essential coordinate. In the PC case it also identifies the two quotient factors and proves the star bound on both original parents. General Theorems 41–44 remain open. A parent is called *rooted* below when there is a strong history from the original algebra to that parent. [Relative obstructions](ZhukCSP/RelativeFourObstructions.lean) · [Crucial columns](ZhukCSP/CrucialColumnTypes.lean) · [PC graphs](ZhukCSP/RelativeCrucialPCGraphs.lean) · [Zhuk, §§2–3](https://arxiv.org/html/2404.01080v2#S2)

### Strong parents, factorization and separation

| Number in v2 | Kernel-checked scope |
|---|---|
| 7, 84 and 86 | For an irreducible equality congruence on any quotient, linearity is equivalent to the existence of a reflexive self-bridge whose diagonal contains an off-equality pair. A normalized bridge gives an abelian group on each star block and one prime for all blocks, including zero-dimensional ones. Every subalgebra contained in one linear star block is BA- and center-free. The displayed claim about the original symmetric bridge in 84 and 86(3) has the counterexample below. [Uniform prime](ZhukCSP/UniformStarPrime.lean) · [Star subalgebras](ZhukCSP/LinearStarSubalgebras.lean) |
| 78(d,s), 79 and 80 | Two independently chosen mixed histories may both pass through dividing steps. Their inhabited intersection sees one class or every class of a parent divisor. In the one-class case the intersection of the actual history kernels lies in that divisor. Every simultaneous BA and center in a parent meets the independent strong subalgebra. Subdirect support and the fourth-corner conclusion for parallel pins follow. [Mixed histories](ZhukCSP/MixedStrongIntersection.lean) · [Four corners](ZhukCSP/DividingPinCorners.lean) |
| 90–94 and 13 | A common neighbor can be chosen in the specified second parent. Full ambient linkage of the quotient labels gives one such neighbor for all labels. A maximal ambient congruence separating a BA- and center-free parent image has the required star. Every nontrivial rooted parent has a proper BA, C, L or PC step. In the noncollapsed dividing branch of 94, the descended factor retains the original type and the kernel bound on the parent. [Links](ZhukCSP/StrongParentLinks.lean) · [Divisors](ZhukCSP/StrongParentDivisors.lean) · [Typed images](ZhukCSP/TypedFactorImages.lean) |
| 14 and 15 | All the stated backward clauses of 14, the local forward clauses, 14(ft,fm) and 15(t,m) hold in the CSP signature. The forward history clauses 14(f) and 15(f) hold for segments with rooted starting parent. The image parent in (fm,m) is S-free. The unrestricted unrooted history formulation remains open. [Histories](ZhukCSP/StrongForwardImages.lean) · [Typed images](ZhukCSP/TypedFactorImages.lean) |
| 16 and 17 | Saturated local steps descend and lift. Dividing steps in 16(t) retain their type when the saturated source parent is rooted. The history equivalence in 16(f) has a rooted quotient parent. In 17, (f) holds on rooted history segments, (t) holds on its stated rooted parent, and (e) holds for dividing tags with the kernel containment. Universally tagged local steps can collapse in (e). [Quotient restrictions](ZhukCSP/TypedQuotientRestrictions.lean) · [Local collapse](ZhukCSP/SaturatedStrongSteps.lean) |
| 18–22 | All six parts of 18 hold on occupied boxes, including the exact type in (m1) at an S-free projected parent. Both parts of 20 preserve mixed histories and the actual step tag. Theorem 21 and Corollary 22 give the BA, central pair, linear bridge and PC pair classifications. In 21 the PC congruences coincide. In 22 the PC quotient graph is bijective and the linear bridge has diagonal equal to the saturated two-coordinate projection. The Phase 9 qualifications to 19 still apply. [MT projection](ZhukCSP/DividingTableConsistency.lean) · [Intersections](ZhukCSP/StrongMeetTheorem.lean) · [Theorem 21](ZhukCSP/SameCarrierObstructions.lean) · [Corollary 22](ZhukCSP/RelativeFourObstructions.lean) |
| 23, 24, 95 and 96 | A finite intersection of parallel pins has a history of its own dividing type when its parent is rooted. Taking rectangular closure preserves feasibility of a two-sided MT box whenever the parent box is inhabited. The two sides may have different dividing types. [Typed paths](ZhukCSP/RectangularStrongParents.lean) · [Rectangular closure](ZhukCSP/RectangularMultiRestrictions.lean) |
| 25 and 97 | Lemma 97 separates a disjoint MT child and a strong second parent using ambient typed congruences whose stars cover the first parent. For 25, a maximal separator is a finite meet of such tags when the image parent in the separator quotient is S-free. A single pin still projects with its type without that freeness assumption. For an arbitrary MT child, an irreducible maximal separator has the asserted type. The resulting star bound covers an intermediate parent containing the child. Coverage of the **original** parent for arbitrary MT boxes remains open. [Lemma 97](ZhukCSP/StrongParentSeparation.lean) · [Finite meet](ZhukCSP/MaximalSeparatingTags.lean) · [Single pin](ZhukCSP/SinglePinSeparators.lean) · [Irreducible separator](ZhukCSP/MultiPinSeparators.lean) |

**The bridge in Lemmas 84 and 86(3).** On \(\mathbb Z/3\mathbb Z\), take the four-ary sum and the relation \(H(a,b,c,d)\) defined by \(a-b=d-c\). The operation is a special WNU. The bridge is symmetric under exchange of the ordered pairs, has full pair projections and full diagonal projection, and has irreducible equality with full star. It omits \((1,0,1,0)\). Every one-chart equal-difference relation contains that tuple, for any choice of chart. The common-witness square \(H\circ H^{\mathsf T}\) gives ordinary equal differences. More generally, for a heap-closed bridge with full diagonal and pair projections between abelian groups, an additive isomorphism carries the first difference to the second. The proof of Lemma 7 reconstructs the group and normalizes the bridge before using a difference chart. [Counterexample and square](ZhukCSP/ReversedDifferenceBridge.lean) · [Classification in affine charts](ZhukCSP/AffineBridgeDifferences.lean) · [Group reconstruction](ZhukCSP/NormalizedBridgeGroups.lean) · [Zhuk, §5.4](https://arxiv.org/html/2404.01080v2#S5.SS4)

### From strong boxes to crucial constraints

| Number in v2 | Kernel-checked scope | Outstanding assertion |
|---|---|---|
| 31 | On the finite one-consistent ambient network and one-consistent rooted S-free parent box, arbitrary minimal ML, MPC or MD children give an empty row or a one-consistent reduction. Repeated occurrences respect equality. [Minimal table reductions](ZhukCSP/DividingTableConsistency.lean) | The formal statement uses 1-consistency of the original network as well as its parent reduction. This holds in the applications to cycle-consistent instances. |
| 32–35 | Essential crucial incidences are irreducible. The endpoint bridge, row repair argument for 34, and literal occurrence trees of 35 remain available. [Incidence repairs](ZhukCSP/CriticalCoordinateRepairs.lean) · [Trees](ZhukCSP/TreeReductionSteps.lean) | 34(p) uses the crucial-row hypotheses recorded in Phase 9. |
| 36–37 | Tree pruning below arbitrary mixed parents has strong output at each inhabited coordinate. A BA or C pin extends with its original local type. A PC pin gives an inhabited strong one-consistent reduction and an MPC step at every S-free parent. [Pruning](ZhukCSP/StrongTreeClosure.lean) · [BA and C](ZhukCSP/RelativeLocalExtensions.lean) · [PC](ZhukCSP/RelativePCReductions.lean) | Complete for the finite CSP setting, with cycle consistency of the ambient network in 37. |
| 38 | On a subdirect crucial row every cut is rectangular for all three dividing types. With a one-consistent parent, every essential coordinate has the specified incidence type. For PC the entire relation is the inverse image of a two-factor isomorphism, the two stars cover the original parents, and exactly two coordinates are essential. [All cuts](ZhukCSP/RelativeCrucialRectangles.lean) · [All incidence types](ZhukCSP/CrucialColumnTypes.lean) · [PC case](ZhukCSP/RelativeCrucialPCGraphs.lean) | For a general L or D box, prove \((D_i^{(1)})^2\subseteq\operatorname{Con}(R,i)^*\) at every essential coordinate. |
| 39–40 | In a strong witness parent mapping into one linear star block, any finite inhabited intersection of local pins preserves every projected label, including for S-pins. The finite maximal-pin separation and the perfect prime-incidence case are available. [Star-block lifting](ZhukCSP/StarBlockPinLifting.lean) · [Single-pin reduction](ZhukCSP/SinglePinSeparation.lean) | Construct the split-occurrence witness on the unrestricted instance. In the dividing case, compose the two bridges and show that the diagonal contains the original solution projection. General 40 is open. |
| 41 | On the original scopes with surjective scope views, a family of compatible table weakenings has no common surviving class. Each selected network fails at a class surviving all the others. Each of its rows has an assignment at that class satisfying the other rows and all its strict compatible weakenings. This supplies the semantic family selection in structural Case 2. The natural-valued two-part induction and the linked-cover lifting branch of (2) remain checked. [Class-family selection](ZhukCSP/Theorem41ClassWeakenings.lean) · [Induction](ZhukCSP/WeakeningMeasure.lean) · [Linked-cover branch](ZhukCSP/CoverPrimeRestriction.lean) | Construct the required covering or the connected linear alternative, justify the reductions and weakenings in the induction, and apply the general exclusion of 40. |
| 42–44 | The nonlinked component argument, conditional PC-class lifting, and empty-row and connected original prime-incidence parameter branches from Phase 9 remain checked. Lemma 31 now supplies the reduction alternative used in 44. [PC lifting](ZhukCSP/CopiedPCClassLifting.lean) · [Components](ZhukCSP/ComponentPinRestriction.lean) · [Parameter fibres](ZhukCSP/TranslatedParameterFibres.lean) | For 42, construct the cover enlargement realizing a missing class. For 43, finish safe restrictions on linked components. For 44, extract the hyperplane certificate on an original incidence in the 41(1c) case. |

**Algebraic obligation at the end of Phase 10 (resolved in Phase 11).** Let \(C\le_{MT} B\ll A\), let \(D\ll A\) meet \(B\), and let \(\sigma\) be maximal among congruences separating \(C\) and \(D\). After quotienting by \(\sigma\), a single pin cannot fall into the S alternative of 14(ft), since 78(s) would make it meet the image of \(D\). For several pins the first lost intersection occurs at a typed single step, but its parent can be smaller than \(B\). It remains to obtain separating tags whose stars contain \(B^2\) when \(B/\sigma\) has a proper simultaneous absorber and center. In the actual row proof a single pair of rows witnesses every strict extension of the pulled-back incidence. This already determines the type, independently of the outstanding star bound. [First loss](ZhukCSP/MultiPinSeparators.lean) · [Row witnesses](ZhukCSP/RowPairWeakenings.lean) · [Original formulation](https://arxiv.org/html/2404.01080v2#S2.SS3)

Equivalently, the missing step is pairwise. For \(c\in C\) and \(d\in D\), find a congruence \(\tau\) of the pin type with \(\sigma\subseteq\tau\), \(B^2\subseteq\tau^*\), and \((c,d)\notin\tau\). Intersecting all such tags then gives a separating congruence above \(\sigma\), so maximality gives equality. Finiteness lets one select one tag per off-kernel pair. Lemma 97 supplies a tag on the right parent. The additional demand here is that it contain \(\sigma\). [Separation on the original parent](ZhukCSP/StrongParentSeparation.lean) · [Quotient and maximality argument](ZhukCSP/MaximalSeparatingTags.lean)

### Phase 10 theorem index

The 78 new library modules contain 5,122 lines and 235 named theorems and lemmas. The umbrella adds nine imports. The package now has 399 modules including the umbrella, 29,660 Lean lines and 1,504 named theorems and lemmas. The audit includes all 289 new public declarations, giving 1,755 declarations in total. The 320 pre-existing library sources retain their Phase 9 hashes. [Audit declarations](Audit.lean) · [Serial kernel transcript](build/phase10-audit.log)

The full serial audit passed in 540.43 seconds with zero warnings and zero errors. Each new module took 1.19–2.04 seconds in that run. All 399 objects are fresh, and the umbrella reaches every module. A separate scan of all 400 Lean sources, including comments and the audit commands, found zero occurrences of the seven forbidden tokens. The 1,755 axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. Of the 235 new theorems, 229 use all three, four use none, one uses only `propext`, and one uses `propext` and `Quot.sound`. [Per-declaration kernel reports](build/phase10-audit.log)

<details>
<summary>All 78 new modules and their 235 named theorems</summary>

**Mixed strong histories and forward images**

| Module | Lines | Theorem declarations |
|---|---:|---|
| [FreeLabelPowers](ZhukCSP/FreeLabelPowers.lean) | 69 | `free_label_power`, `free_box_onto`, `full_of_column` |
| [CommonClassLifts](ZhukCSP/CommonClassLifts.lean) | 79 | `ClassLift.mono`, `common_neighbor_of_pairs`, `ambient_class_lift` |
| [TaggedStrongHistories](ZhukCSP/TaggedStrongHistories.lean) | 73 | `TaggedHistory.strong`, `Strong.tagged`, `TaggedHistory.fixed`, `Factor.label_compatible`, `Factor.support_label` |
| [DividingSaturations](ZhukCSP/DividingSaturations.lean) | 94 | `saturation_from_parent`, `prefix_class_lift`, `TaggedHistory.prepare`, `TaggedHistory.parent_lift`, `dividing_saturation` |
| [ClassLiftRestrictions](ZhukCSP/ClassLiftRestrictions.lean) | 79 | `labelRow_closed`, `ClassLift.local_pin`, `ClassLift.factor_pin` |
| [SupportedStrongSteps](ZhukCSP/SupportedStrongSteps.lean) | 77 | `ClassLift.local_step`, `anchored_projection` |
| [RelativeStrongTraces](ZhukCSP/RelativeStrongTraces.lean) | 69 | `local_step_on_meet`, `factor_step_on_meet` |
| [JointDividingLifts](ZhukCSP/JointDividingLifts.lean) | 84 | `Factor.parentLabel_compatible`, `Factor.parentLabel_support`, `joint_alternative_of_lift`, `joint_lift_next`, `joint_meeting_next` |
| [MixedStrongIntersection](ZhukCSP/MixedStrongIntersection.lean) | 63 | `mixed_strong_intersection`, `dividing_mixed_intersection`, `singleton_trace_kernel`, `simultaneous_mixed_intersection` |
| [StrongMeetTheorem](ZhukCSP/StrongMeetTheorem.lean) | 55 | `strong_meet_step`, `strong_meet_segment`, `strong_meet_left`, `strong_meet_root`, `strong_of_included` |
| [SubdirectStrongSupports](ZhukCSP/SubdirectStrongSupports.lean) | 71 | `subdirect_strong_supports`, `quotientIncidence_compatible`, `quotientIncidence_support` |
| [StrongCommonNeighbors](ZhukCSP/StrongCommonNeighbors.lean) | 73 | `strong_common_neighbor`, `common_neighbor_of_label_pairs`, `halve_strong_overlap` |
| [StrongParentLinks](ZhukCSP/StrongParentLinks.lean) | 61 | `uniform_label_overlap`, `strong_link_neighbor`, `strong_parent_links`, `strong_reflexive_label_pairs` |
| [StrongParentDivisors](ZhukCSP/StrongParentDivisors.lean) | 62 | `strong_dividing_above`, `strong_typed_divisor`, `next_at_strong_parent` |
| [DividingCongruenceJoins](ZhukCSP/DividingCongruenceJoins.lean) | 79 | `composite_closed`, `composite_refl`, `join_left`, `join_right`, `join_least`, `parent_kernel_bound`, `dividing_join_on_tags` |
| [ReplacementDividingFactors](ZhukCSP/ReplacementDividingFactors.lean) | 70 | `free_of_parent_refinement`, `replacement_divisor` |
| [UniversalColumnAbsorption](ZhukCSP/UniversalColumnAbsorption.lean) | 85 | `fullColumns_central`, `fullColumns_binary`, `linked_fullColumns` |
| [ForwardDividingSteps](ZhukCSP/ForwardDividingSteps.lean) | 88 | `linked_fibre_image`, `nonlinked_fibre_image` |
| [StrongForwardImages](ZhukCSP/StrongForwardImages.lean) | 68 | `forward_dividing`, `forward_strong_segment`, `quotient_strong_segment`, `full_image_subalg`, `forward_strong_root`, `quotient_strong_iff` |
| [MultiFactorImages](ZhukCSP/MultiFactorImages.lean) | 99 | `no_s_step_of_sfree`, `dividing_fibre_transport`, `finite_fibre_transport`, `multi_image_of_transport`, `dividing_multi_image` |

**Linear and PC congruences**

| Module | Lines | Theorem declarations |
|---|---:|---|
| [SpanCongruenceBridges](ZhukCSP/SpanCongruenceBridges.lean) | 57 | `span_kernel_bridge`, `common_witness_square` |
| [DividingBridgeRigidity](ZhukCSP/DividingBridgeRigidity.lean) | 64 | `adjacent_le_rigid`, `Factor.rigid_pull` |
| [LinearAndPCBridgeTests](ZhukCSP/LinearAndPCBridgeTests.lean) | 70 | `pc_rigid_diagonal`, `linear_star_bridge`, `linear_not_rigid` |
| [ReversedDifferenceBridge](ZhukCSP/ReversedDifferenceBridge.lean) | 64 | `ReversedDifference.special`, `ReversedDifference.full_star`, `ReversedDifference.irreducible`, `ReversedDifference.symmetric`, `ReversedDifference.full_projections`, `ReversedDifference.no_difference_chart`, `ReversedDifference.square_is_difference` |
| [AffineBridgeDifferences](ZhukCSP/AffineBridgeDifferences.lean) | 67 | `bridge_difference_origin`, `affine_bridge_difference_equiv`, `symmetric_bridge_difference_involutive`, `affine_bridge_square_difference` |
| [RigidDividingFactors](ZhukCSP/RigidDividingFactors.lean) | 62 | `rigid_adjacent_agree`, `dividing_tag_star`, `rigid_pin_forward`, `polynomial_factor_forward` |
| [DividingTypeIsomorphisms](ZhukCSP/DividingTypeIsomorphisms.lean) | 60 | `congruence_ext_rel`, `linear_of_isomorphism`, `Factor.iso_of_kernel`, `Factor.linear_iff_of_kernel`, `rigid_disjoint_factors` |
| [BridgeEdgeCancellation](ZhukCSP/BridgeEdgeCancellation.lean) | 80 | `bridge_slice_test`, `bridge_cancel_edge`, `bridge_exception`, `bridge_support_transitive` |
| [NormalizedStarBlocks](ZhukCSP/NormalizedStarBlocks.lean) | 66 | `star_reverse`, `star_le_optimal`, `nonrigid_star_congruence` |
| [BridgeBinaryTranslations](ZhukCSP/BridgeBinaryTranslations.lean) | 55 | `full_bridge_binary_translations` |
| [NormalizedBridgeGroups](ZhukCSP/NormalizedBridgeGroups.lean) | 57 | `normalized_bridge_group` |
| [LocalStarGroupCharts](ZhukCSP/LocalStarGroupCharts.lean) | 44 | `nonrigid_star_group_data` |
| [StarDifferencePowers](ZhukCSP/StarDifferencePowers.lean) | 61 | `StarGroupData.multiple_closed`, `StarGroupData.multiple_chart`, `StarGroupData.multiple_refl`, `StarGroupData.uniform_multiple` |
| [UniformStarPrime](ZhukCSP/UniformStarPrime.lean) | 76 | `StarGroupData.prime_annihilator`, `elementary_group_chart`, `StarGroupData.linear`, `linear_iff_nonrigid` |
| [LinearStarSubalgebras](ZhukCSP/LinearStarSubalgebras.lean) | 36 | `bridge_chart_absorption`, `linear_star_subalgebra_free` |
| [AdjacentDividingTypes](ZhukCSP/AdjacentDividingTypes.lean) | 52 | `Factor.rigid_of_nonlinear`, `adjacent_factor_linearity`, `DividingType.transfer`, `Factor.step_matches`, `retag_dividing_step` |
| [TypedFactorImages](ZhukCSP/TypedFactorImages.lean) | 58 | `typed_dividing_image`, `typed_forward_step`, `typed_fibre_transport`, `typed_multi_image` |
| [TypedQuotientRestrictions](ZhukCSP/TypedQuotientRestrictions.lean) | 55 | `quotient_step_alternatives`, `quotient_multi_restriction`, `dividing_preimage_iff` |

**Relative boxes, obstructions and rectangularity**

| Module | Lines | Theorem declarations |
|---|---:|---|
| [FiniteStrongBoxes](ZhukCSP/FiniteStrongBoxes.lean) | 62 | `strong_family_meet`, `subdirect_box_segment`, `subdirect_box_projection` |
| [MultiStrongBoxes](ZhukCSP/MultiStrongBoxes.lean) | 91 | `multi_of_weak_family`, `MultiStep.strong_root`, `multi_step_on_meet`, `multi_family`, `subdirect_multi_box` |
| [DisjointStrongPins](ZhukCSP/DisjointStrongPins.lean) | 97 | `strong_pin_meets_step`, `local_pin_meets_factor`, `binary_pin_meets_center`, `disjoint_pin_types`, `factor_pin_stable`, `disjoint_factor_containment`, `disjoint_factor_agreement` |
| [RelativePinObstructions](ZhukCSP/RelativePinObstructions.lean) | 76 | `strict_pin_trace`, `pair_of_obstructed_pins`, `obstructed_pin_pair` |
| [RelativeObstructionBridges](ZhukCSP/RelativeObstructionBridges.lean) | 87 | `obstruction_coordinate_pair`, `obstruction_central_card`, `relative_obstruction_types` |
| [CentralPairDescent](ZhukCSP/CentralPairDescent.lean) | 61 | `central_three_pins`, `central_pair_in_strong_parent` |
| [RelativePCObstructions](ZhukCSP/RelativePCObstructions.lean) | 74 | `rigid_obstruction_kernels`, `common_kernel_obstruction_card`, `rigid_obstruction_graph` |
| [RelativeFourObstructions](ZhukCSP/RelativeFourObstructions.lean) | 57 | `relative_four_obstructions` |
| [SameCarrierObstructions](ZhukCSP/SameCarrierObstructions.lean) | 35 | `same_carrier_four_obstructions` |
| [DividingPinCorners](ZhukCSP/DividingPinCorners.lean) | 38 | `same_dividing_pin`, `dividing_pin_fourth_corner` |
| [BinaryRectangularHull](ZhukCSP/BinaryRectangularHull.lean) | 51 | `rectHull_of_row`, `rectHull_rectangular`, `rectHull_flip`, `rectHull_link`, `rectHull_iff_link`, `rectHull_compatible` |
| [SaturatedPinTraces](ZhukCSP/SaturatedPinTraces.lean) | 49 | `local_factor_inside`, `restore_fixed_pin_history` |
| [DividingHistoryFibres](ZhukCSP/DividingHistoryFibres.lean) | 72 | `mem_saturatedBy`, `subset_saturatedBy`, `history_fibre_data`, `restore_two_history_fibres` |
| [RectangularDividingPins](ZhukCSP/RectangularDividingPins.lean) | 67 | `rectangular_pin_saturation`, `rectangular_dividing_pins` |
| [RectangularStrongParents](ZhukCSP/RectangularStrongParents.lean) | 80 | `rectangular_pin_parent`, `FactorPath.strong`, `multi_factor_path` |
| [RectangularMultiRestrictions](ZhukCSP/RectangularMultiRestrictions.lean) | 51 | `rectangular_factor_path`, `rectangular_multi_box`, `crucial_rectangular_cut` |
| [RelativeRowBoxes](ZhukCSP/RelativeRowBoxes.lean) | 57 | `row_side_box`, `splice_relation_subdirect` |
| [RelativeCrucialRectangles](ZhukCSP/RelativeCrucialRectangles.lean) | 74 | `corner_meets_relative_multi`, `crucial_row_all_cuts` |
| [RelativePCPinFamilies](ZhukCSP/RelativePCPinFamilies.lean) | 55 | `pc_pair_inside_parent`, `pc_family_inside_parent` |
| [RelativePCFactorPairs](ZhukCSP/RelativePCFactorPairs.lean) | 75 | `relative_pc_factor_pair` |
| [RelativeCrucialPCGraphs](ZhukCSP/RelativeCrucialPCGraphs.lean) | 72 | `relative_crucial_pc_graph`, `graph_shared_tail`, `graph_two_essential_columns` |

**Separation, row incidences and crucial instances**

| Module | Lines | Theorem declarations |
|---|---:|---|
| [CrossingDividingPins](ZhukCSP/CrossingDividingPins.lean) | 42 | `crossing_dividing_type` |
| [FirstDisjointSteps](ZhukCSP/FirstDisjointSteps.lean) | 49 | `TaggedHistory.first_disjoint`, `FactorPath.first_disjoint`, `crossing_multi_type` |
| [StarTagSaturations](ZhukCSP/StarTagSaturations.lean) | 71 | `step_parent_star_tag`, `single_multi_step`, `saturated_multi_comparison` |
| [StrongParentSeparation](ZhukCSP/StrongParentSeparation.lean) | 41 | `multi_separated_by_star_tags`, `distinguishing_parent_tag` |
| [MaximalSeparatingTags](ZhukCSP/MaximalSeparatingTags.lean) | 80 | `pull_parent_star_tag`, `maximal_separator_tag`, `maximal_separator_finite_meet` |
| [SinglePinSeparators](ZhukCSP/SinglePinSeparators.lean) | 68 | `local_s_meets_parent`, `separated_single_pin_image`, `tag_of_irreducible_separator`, `irreducible_maximal_separator` |
| [MultiPinSeparators](ZhukCSP/MultiPinSeparators.lean) | 49 | `multi_separator_local_tags`, `irreducible_multi_separator_type` |
| [DividingTableConsistency](ZhukCSP/DividingTableConsistency.lean) | 78 | `subdirect_dividing_projection`, `minimal_dividing_consistency` |
| [StrongTreeClosure](ZhukCSP/StrongTreeClosure.lean) | 60 | `enforce_strong_fibre`, `maximal_strong_tree_reduction` |
| [RelativeCentralTreePins](ZhukCSP/RelativeCentralTreePins.lean) | 73 | `relative_central_tree_pair`, `relative_central_loop` |
| [RelativeLocalExtensions](ZhukCSP/RelativeLocalExtensions.lean) | 53 | `relative_local_pin_extension` |
| [RelativePCTreePins](ZhukCSP/RelativePCTreePins.lean) | 60 | `relative_pc_tree_pins` |
| [RelativePCReductions](ZhukCSP/RelativePCReductions.lean) | 70 | `relative_pc_pin_extension` |
| [RowColumnKernels](ZhukCSP/RowColumnKernels.lean) | 63 | `rowSection_compatible`, `rowSection_onto`, `rowSection_rectangular`, `column_kernel_update`, `same_tail_column_kernel` |
| [RowPairWeakenings](ZhukCSP/RowPairWeakenings.lean) | 64 | `row_pair_weakening_closed`, `row_pair_weakening_strict`, `crucial_column_star_pair` |
| [CrucialColumnTypes](ZhukCSP/CrucialColumnTypes.lean) | 67 | `star_below_larger`, `crucial_column_type` |
| [StarBlockPinLifting](ZhukCSP/StarBlockPinLifting.lean) | 62 | `local_pin_star_image`, `finite_local_star_lifting` |
| [CrucialClassFamilies](ZhukCSP/CrucialClassFamilies.lean) | 67 | `crucial_class_family` |
| [Theorem41ClassWeakenings](ZhukCSP/Theorem41ClassWeakenings.lean) | 42 | `table_class_weakenings` |

</details>


## Phase 11. Original-parent stars, crucial covers and safe restrictions

Lemmas 25 and 38 give the star bound on the original strong parent, including mixed MD children. Lemma 39 and Corollary 40 hold for actual constraint occurrences. The structural induction has one open case in Theorem 41. The PC restriction, the BA/C/PC equivalence and the prime-hyperplane classification below are deductions from that case. [Zhuk, §§3.2–3.4](https://arxiv.org/html/2404.01080v2#S3.SS3)

| Result | Kernel-checked statement |
|---|---|
| 25 and 38 | For each pair outside a maximal separating congruence \(\sigma\), there is a congruence of the pin type containing \(\sigma\), excluding the pair, and whose star contains \(B^2\). Their finite meet is \(\sigma\). One-consistency in the parent box lifts this bound to every essential column of the crucial row. [Separating tags](ZhukCSP/OriginalParentStar.lean) · [Incidence stars](ZhukCSP/CrucialColumnStars.lean) |
| 39 and 40 | Under 39's subdirectness and type hypotheses, the unrestricted split instance supplies a bridge from the dividing pin to the selected incidence. Their types agree and the bridge diagonal contains the original solution projection. The PC case includes the hypothesis that the pin has a dividing type. An all-weaker witness for a linear row is impossible after the specified local reductions. [Lemma 39](ZhukCSP/Theorem39.lean) · [Corollary 40](ZhukCSP/Corollary40.lean) |
| 41 | The proof applies `Nat.strong_induction_on` directly to the sum of the cardinalities of the parent domains on the same finite variable set. Under the smaller-mass hypothesis, the local-parent case lifts cruciality, both alternatives yield 41(2), and a dividing parent gives 41(1a) on every cut. If no dividing class survives, 41(1b) or 41(1c) follows independently of the induction hypothesis. A dividing PC step always has a surviving class. The joint theorem still requires the surviving-class construction. [No surviving linear class](ZhukCSP/EmptyClassAlternative.lean) · [PC classes](ZhukCSP/SurvivingDividingClass.lean) · [Induction](ZhukCSP/StructuralCoverInduction.lean) · [Joint conclusion](ZhukCSP/Theorem41FromFreeParent.lean) |
| 42 | A cover with maximal proper PC-class spectrum can be tested at a missing class. One tree at each root realizes the pruned domain there. In the connected case subdirectness extends to the internal tree variables. In the linked-cover case a weakened row enlarges the spectrum. These facts give a solution through the specified PC block, conditional on the structural construction uniformly over finite variable sets. [Tree witnesses](ZhukCSP/AttachedPCWitnesses.lean) · [Both cover cases](ZhukCSP/AttachedPCBranches.lean) · [Theorem 42](ZhukCSP/Theorem42From41.lean) |
| 43 / 5.5–5.6 | On any compatible finite cycle-consistent irreducible instance with inhabited domains, satisfiability is equivalent to satisfiability with one variable in the designated BA, central or PC block, conditional on the same structural construction. Duplicate variables in an input scope and dummy columns are allowed. [Theorem 43](ZhukCSP/Theorem43From41.lean) |
| 44 / 5.7 | The empty-row, connected and expanded-cover cases give the empty set, the full parameter group, or a fibre of a surjective additive map to a prime field. In 41(1c), subdirectness after simultaneous weakening forces the selected component to retain an original row. Its prime label transfers to the original incidence even if some tail columns are omitted. The deduction from the structural induction is proved for distinct essential columns. An adapter from the staged raw-list formulation still needs to preserve its linkedness and weakening hypotheses. [Retained prime label](ZhukCSP/RetainedPrimeIncidence.lean) · [Expanded-cover case](ZhukCSP/CoveredParameterHyperplane.lean) · [Parameter image](ZhukCSP/ParameterImageReduction.lean) · [Theorem 44](ZhukCSP/Theorem44FromFreeParent.lean) |

### Phase 11 handoff in Theorem 41, resolved in Phase 12

Let \(B\) be a one-consistent strong reduction of a finite cycle-consistent irreducible instance on distinct essential scopes. Assume cruciality in \(B\), rectangularity across every cut, and that every \(B_v\) has neither a proper binary absorber nor a proper center. Fix a proper linear or PC dividing step at \(z\) with congruence \(\sigma\). At least one \(\sigma\)-class at \(z\) survives one-consistency after the class is imposed on \(B\). The structural conclusion is available on same-variable weakenings at strictly smaller mass. The required conclusion is a connected linear instance with subdirect solutions or a crucial expanded cover containing a linked connected subinstance whose solutions miss a domain value. This is the hypothesis named `FreeParentCoverStep`. [Exact statement](ZhukCSP/StructuralCoverInduction.lean) · [Cover alternative](ZhukCSP/CrucialCoverAlternative.lean)

When the surviving-class family is empty, the checked proof chooses one support tree that tests every class and weakens it until each remaining row is crucial for a common class of all anchor copies. An original all-weaker witness lifts with equal values at all copies. Each essential original column is therefore retained. Lemma 39 on a minimal set of pinned occurrences produces a bridge, and tree extension puts a whole original walk in its diagonal. This gives the structural alternative. [Tree weakening](ZhukCSP/NoSurvivingClass.lean) · [Row retention](ZhukCSP/CommonClassOrigins.lean) · [Minimal occurrences](ZhukCSP/MinimalDividingOccurrences.lean) · [Bridge transport](ZhukCSP/RetainedDividingRoutes.lean)

For a nonempty family, Lean checks finite class elimination and the common-class solution criterion for a concrete synchronized union of tree-augmented covers. It also checks that crucialization retains each marked table whose weakening recovers a solution in the box. What remains is to realize those marked-component witnesses using the smaller-mass covers when a member fails the connected-linear alternative. When every member is connected linear, the remaining construction must locate a killed anchor occurrence for each retained original incidence and obtain a bridge along an original walk through the appropriate tree or connected member. [Family of weakenings](ZhukCSP/Theorem41ClassWeakenings.lean) · [Finite elimination](ZhukCSP/SimultaneousClassTrees.lean) · [Synchronized solutions](ZhukCSP/PrunedClassSpectra.lean) · [Marked component](ZhukCSP/CrucialMarkedCover.lean) · [Tree paths](ZhukCSP/ForestBridgePaths.lean)

### Phase 11 theorem index

The 82 new proof modules contain 4,840 lines and 181 named theorems. Six umbrella imports bring the totals to 481 modules, 34,506 Lean lines and 1,685 named theorems and lemmas. The full serial audit returned 2,009 declaration reports, including all 254 new public declarations, in 11 minutes 23 seconds. Every compiled module had a fresh output. The audit recorded zero errors, warnings and forbidden source tokens. The axiom union was exactly `{propext, Classical.choice, Quot.sound}`. The 398 earlier proof modules retain their Phase 10 hashes. [Audit declarations](Audit.lean) · [Serial kernel transcript](build/phase11-audit.log)

<details>
<summary>All new named theorems by module</summary>

| Module | Lines | Theorem declarations |
|---|---:|---|
| [AffineBinaryTerms](ZhukCSP/AffineBinaryTerms.lean) | 70 | `hom_binaryRecovery`, `sum_binaryRecovery`, `binaryFree_of_recovery`, `linear_block_recovery` |
| [AttachedPCBranches](ZhukCSP/AttachedPCBranches.lean) | 63 | `connected_pc_impossible`, `covered_pc_impossible` |
| [AttachedPCWitnesses](ZhukCSP/AttachedPCWitnesses.lean) | 71 | `spectrum_inclusion`, `misses_class`, `weakened_at_class`, `root_incidence` |
| [CanonicalCrucialIncidences](ZhukCSP/CanonicalCrucialIncidences.lean) | 62 | `split_rectangle_of_cut`, `canonical_crucial_incidences`, `Origin.copy_rectangle` |
| [ClassSynchronizedCover](ZhukCSP/ClassSynchronizedCover.lean) | 97 | `mem_domains`, `tag_mem`, `tag_satisfied` |
| [ClassSynchronizedSolutions](ZhukCSP/ClassSynchronizedSolutions.lean) | 81 | `solution_iff`, `weakened_component` |
| [CommonClassOrigins](ZhukCSP/CommonClassOrigins.lean) | 44 | `retained_common_class_row` |
| [Corollary40](ZhukCSP/Corollary40.lean) | 25 | `zhuk_40` |
| [CoverRootCopies](ZhukCSP/CoverRootCopies.lean) | 60 | `cover_on_root_copy` |
| [CoverRowEnlargement](ZhukCSP/CoverRowEnlargement.lean) | 56 | `weakened_here`, `weakened_else`, `enlarged_solution`, `spectrum_enlarge` |
| [CoveredLocalPins](ZhukCSP/CoveredLocalPins.lean) | 78 | `incidence_of_missing_solution`, `cover_forbids_parent_solution`, `covered_absorbing_pin_contradiction` |
| [CoveredPCClassBoxes](ZhukCSP/CoveredPCClassBoxes.lean) | 62 | `full_box_domains`, `cover_pc_class_box`, `parallel_pc_fibre` |
| [CoveredParameterHyperplane](ZhukCSP/CoveredParameterHyperplane.lean) | 51 | `covered_parameter_hyperplane` |
| [CrucialColumnStars](ZhukCSP/CrucialColumnStars.lean) | 64 | `crucial_column_original_parent` |
| [CrucialCoverAlternative](ZhukCSP/CrucialCoverAlternative.lean) | 40 | `exists_crucial_incidence` |
| [CrucialMarkedCover](ZhukCSP/CrucialMarkedCover.lean) | 71 | `crucialize_marked_cover` |
| [CrucialOverlapConnectivity](ZhukCSP/CrucialOverlapConnectivity.lean) | 74 | `crucial_unfragmented`, `crucial_nonempty_scope`, `overlap_connects`, `connects_of_reversed`, `adjacency_of_anchor_paths` |
| [CrucialStructuralBase](ZhukCSP/CrucialStructuralBase.lean) | 46 | `free_of_no_local_step`, `nontrivial_crucial_coordinate` |
| [CrucialStructureRank](ZhukCSP/CrucialStructureRank.lean) | 45 | `strict_box_mass`, `cover_one_on_same_variables` |
| [DividingAnchorAlternative](ZhukCSP/DividingAnchorAlternative.lean) | 48 | `alternative_of_dividing_routes` |
| [DividingRowDescent](ZhukCSP/DividingRowDescent.lean) | 68 | `strict_minimal_dividing_class`, `ranked_dividing_rectangles` |
| [EmptyClassAlternative](ZhukCSP/EmptyClassAlternative.lean) | 49 | `alternative_of_no_linear_class` |
| [EssentialCrucialRows](ZhukCSP/EssentialCrucialRows.lean) | 63 | `essential_view_onto`, `essential_closed`, `essential_preserves_cover`, `crucial_essential_rows` |
| [EssentialScopes](ZhukCSP/EssentialScopes.lean) | 70 | `agree_essential`, `essential_rows`, `essential_scope_injective`, `essential_columns` |
| [FirstLostCoordinate](ZhukCSP/FirstLostCoordinate.lean) | 51 | `Strong.first_pin`, `first_lost_coordinate` |
| [ForestBridgePaths](ZhukCSP/ForestBridgePaths.lean) | 47 | `extend_prescribed_tree`, `forest_diagonal_tracks_path` |
| [JoinedPinLoss](ZhukCSP/JoinedPinLoss.lean) | 41 | `compare_joined_pins` |
| [LinearMaximalSeparators](ZhukCSP/LinearMaximalSeparators.lean) | 58 | `linear_tag_recovery`, `linear_separator_binaryFree`, `linear_maximal_separator_tag`, `linear_maximal_separator_meet` |
| [LiteralSupportTrees](ZhukCSP/LiteralSupportTrees.lean) | 59 | `literal_support_tree` |
| [LocalCrucialSafety](ZhukCSP/LocalCrucialSafety.lean) | 46 | `local_crucial_alternative_impossible` |
| [LocalStructureDescent](ZhukCSP/LocalStructureDescent.lean) | 54 | `lift_absorbing_alternative`, `ranked_local_structure` |
| [LocalWeakeningDescent](ZhukCSP/LocalWeakeningDescent.lean) | 52 | `local_descent_crucial` |
| [MarkedComponentReindex](ZhukCSP/MarkedComponentReindex.lean) | 45 | `push_row_walk`, `reindex_marked_component` |
| [MarkedCrucialRows](ZhukCSP/MarkedCrucialRows.lean) | 59 | `literal_closed`, `literal_semantics`, `literal_crucial`, `retains_marked` |
| [MaximalPCStarLift](ZhukCSP/MaximalPCStarLift.lean) | 62 | `copyValue_hom`, `lift_at_maximal_spectrum` |
| [MaximalPCStructuralAlternative](ZhukCSP/MaximalPCStructuralAlternative.lean) | 73 | `pc_attachment_alternative` |
| [MinimalDividingOccurrences](ZhukCSP/MinimalDividingOccurrences.lean) | 71 | `minimal_dividing_occurrences` |
| [MinimalParameterClasses](ZhukCSP/MinimalParameterClasses.lean) | 59 | `minimal_class_through`, `full_linear_divides_iff`, `LinearQuotientChart.minimal_class` |
| [MinimalSeparatorPins](ZhukCSP/MinimalSeparatorPins.lean) | 67 | `minimal_missing_pins`, `minimal_separating_family_linear` |
| [NoSurvivingClass](ZhukCSP/NoSurvivingClass.lean) | 63 | `no_surviving_class_tree` |
| [NonlinearRowTypes](ZhukCSP/NonlinearRowTypes.lean) | 59 | `linear_row_excludes_nonlinear_pins` |
| [NullaryCrucialStructure](ZhukCSP/NullaryCrucialStructure.lean) | 51 | `nullary_crucial_structure` |
| [OccurrenceSplitAlgebra](ZhukCSP/OccurrenceSplitAlgebra.lean) | 61 | `coord_onto`, `spare_onto`, `left_onto`, `right_onto` |
| [OriginalParentStar](ZhukCSP/OriginalParentStar.lean) | 47 | `original_parent_separator_tag`, `maximal_separator_parent_meet`, `irreducible_separator_original_parent` |
| [PCClassTreeReduction](ZhukCSP/PCClassTreeReduction.lean) | 70 | `pc_class_tree_reduction` |
| [ParameterClassConsistency](ZhukCSP/ParameterClassConsistency.lean) | 41 | `sfree_full`, `parameter_class_consistency` |
| [ParameterImageReduction](ZhukCSP/ParameterImageReduction.lean) | 58 | `sum_hom_additive_translation`, `classify_on_parameter_image` |
| [PrunedClassSpectra](ZhukCSP/PrunedClassSpectra.lean) | 62 | `mem_anchorBox`, `attached_class_iff`, `synchronized_pruned_solution` |
| [RankedLocalSafety](ZhukCSP/RankedLocalSafety.lean) | 65 | `select_essential_crucial`, `ranked_local_safety` |
| [RankedRowRectangles](ZhukCSP/RankedRowRectangles.lean) | 59 | `rectangle_of_essential`, `ranked_retained_rectangle` |
| [RelativeDividingCopies](ZhukCSP/RelativeDividingCopies.lean) | 78 | `valueAt_val`, `valueAt_hom`, `relative_class_incidence` |
| [RelativeLocalPinBoxes](ZhukCSP/RelativeLocalPinBoxes.lean) | 58 | `relative_local_pin_box`, `ranked_local_pin` |
| [RenamedBridgeRoutes](ZhukCSP/RenamedBridgeRoutes.lean) | 38 | `Bridge.rename_equiv` |
| [RetainedCoverTails](ZhukCSP/RetainedCoverTails.lean) | 58 | `Origin.columnHom`, `Origin.tailProjection_onto`, `Origin.split_iff` |
| [RetainedDividingRoutes](ZhukCSP/RetainedDividingRoutes.lean) | 71 | `hom_of_inverse_equiv`, `retained_incidence_type`, `retained_cover_route` |
| [RetainedPrimeIncidence](ZhukCSP/RetainedPrimeIncidence.lean) | 50 | `Origin.retained_rectangle`, `Origin.retained_shared`, `Origin.retained_prime` |
| [RootIncidenceTransport](ZhukCSP/RootIncidenceTransport.lean) | 71 | `fill_root_value`, `fill_tail_value`, `root_incidence_transport` |
| [ScopedCrucialSelection](ZhukCSP/ScopedCrucialSelection.lean) | 70 | `ScopedSelection.compatible`, `ScopedSelection.retains`, `select_scoped_crucial` |
| [SeparatingSubboxes](ZhukCSP/SeparatingSubboxes.lean) | 62 | `specify_dividing_pin`, `maximal_separator_subbox` |
| [SeparatorJoins](ZhukCSP/SeparatorJoins.lean) | 55 | `rectHull_composite_iff`, `maximal_separator_contains`, `parent_tags_refine_separator` |
| [SimultaneousClassTrees](ZhukCSP/SimultaneousClassTrees.lean) | 53 | `uniform_class_tree`, `class_cover_sequence` |
| [SingleTreeCover](ZhukCSP/SingleTreeCover.lean) | 43 | `mem_occurrenceDomains`, `single_tree_solution` |
| [SplitAnchorTypes](ZhukCSP/SplitAnchorTypes.lean) | 75 | `fixed_anchor_local_lift`, `fixed_anchor_factor_bridge` |
| [SplitLossAnchor](ZhukCSP/SplitLossAnchor.lean) | 78 | `aligned_update`, `compare_loss` |
| [SplitOccurrenceTheorem](ZhukCSP/SplitOccurrenceTheorem.lean) | 59 | `pin_incidence` |
| [SplitPinComparison](ZhukCSP/SplitPinComparison.lean) | 41 | `split_pin_comparison` |
| [StrongAnchorClasses](ZhukCSP/StrongAnchorClasses.lean) | 37 | `strong_singleton_below`, `strong_common_anchor` |
| [StructuralCoverInduction](ZhukCSP/StructuralCoverInduction.lean) | 60 | `structure_below_of_free_parent` |
| [SurvivingClassAlternative](ZhukCSP/SurvivingClassAlternative.lean) | 31 | `structure_or_surviving_class` |
| [SurvivingDividingClass](ZhukCSP/SurvivingDividingClass.lean) | 65 | `anchorCode_eq`, `pc_class_survives` |
| [TableOccurrenceSplit](ZhukCSP/TableOccurrenceSplit.lean) | 70 | `splitStarRows_closed`, `splitStarRows_of_weakening` |
| [Theorem39](ZhukCSP/Theorem39.lean) | 81 | `one_of_solution_subdirect`, `table_pin_incidence`, `zhuk_39` |
| [Theorem41FromFreeParent](ZhukCSP/Theorem41FromFreeParent.lean) | 29 | `theorem41_from_free_parent` |
| [Theorem42From41](ZhukCSP/Theorem42From41.lean) | 50 | `theorem42_from_free_parent` |
| [Theorem43From41](ZhukCSP/Theorem43From41.lean) | 42 | `local_root_pin_of_free_parent`, `theorem43_from_free_parent` |
| [Theorem44From41](ZhukCSP/Theorem44From41.lean) | 58 | `theorem44_from_crucial_alternative` |
| [Theorem44FromFreeParent](ZhukCSP/Theorem44FromFreeParent.lean) | 36 | `theorem44_from_free_parent` |
| [TreeAttachmentLifting](ZhukCSP/TreeAttachmentLifting.lean) | 89 | `forest_extension`, `forest_solution`, `forest_weakened_solution`, `forest_subdirect` |
| [TreeAugmentedCover](ZhukCSP/TreeAugmentedCover.lean) | 77 | `forestRoot_name`, `forestAtoms_spec`, `mem_forestDomains`, `forestRoot_domain`, `forestRoot_op` |
| [TreeCoverAtoms](ZhukCSP/TreeCoverAtoms.lean) | 85 | `satisfied`, `op_values_congr`, `closed` |
| [UniformCoverScopes](ZhukCSP/UniformCoverScopes.lean) | 89 | `name_at`, `index_name`, `unique_injective`, `unique_mem`, `unique_solution`, `unique_closed`, `unique_spectrum` |
| [WeakenedCoverOrigins](ZhukCSP/WeakenedCoverOrigins.lean) | 43 | `renamed_compatible`, `retained_of_weakened_subdirect` |

</details>

## Phase 12. The structural alternative and the solver interfaces

The surviving classes at a dividing coordinate give a finite family of literal weakened networks. Each member has a private class which makes it crucial and admits solutions for all other members. If a member fails 41(1b), apply induction to its strictly smaller box on the original variables. Attach its marked subinstance to the other members’ trees, synchronize the anchor classes and then crucialize. The marked rows retain their incidence congruences, connectedness, linkedness and failure of subdirectness. This gives 41(1c) at the parent. [Class family](ZhukCSP/SurvivingClassFamily.lean) · [Marked cover](ZhukCSP/FailedClassMember.lean)

If every member is connected linear, an infeasible member at the parent already gives the alternative. Otherwise, fix an original row and take a parent assignment satisfying its compatible weakening and all other rows. At the class of that assignment some selected member fails. Its forest locates a retained core row or a tree occurrence of the original row. In the tree case, refill that tree and use the last pin which loses its solution. Lemma 39 and a realized tree path give a bridge at the original incidence. Repeating the argument for each row gives the structural alternative, including the one-member family. [Forest proof](ZhukCSP/OriginalClassIncidences.lean) · [Free parent](ZhukCSP/FreeParentCoverStep.lean)

| Result | Verified conclusion |
|---|---|
| 41 | All cuts of a crucial row are rectangular. A crucial instance is connected linear with subdirect solutions or has the specified crucial expanded cover with a linked connected non-subdirect subinstance. Each one-consistent binary absorbing or central reduction in part (2) preserves feasibility. The well-founded induction uses domain mass. [Theorem 41](ZhukCSP/Theorem41.lean) |
| 42–43 | On every compatible, cycle-consistent irreducible instance, a solution exists in each prescribed 2024 root PC block whenever a solution exists. The same equivalence holds for a binary absorbing or geometric central root block. Repeated and inessential columns are allowed. [Theorem 42](ZhukCSP/Theorem42.lean) · [Theorem 43](ZhukCSP/Theorem43.lean) |
| 44 and 5.7 | The liftable parameters form the empty set, the whole group, or one fibre of a surjective additive map to a prime field. The raw-list version allows repeated variables, inessential columns and repeated equal tables at distinct indices. [Theorem 44](ZhukCSP/Theorem44.lean) · [Scalar charts](ZhukCSP/ListScalarCharts.lean) · [List occurrences](ZhukCSP/RawListScopes.lean) |

**Why projection suffices for the raw linear law.** For the Boolean table with rows satisfying \(x=y\) and a free third coordinate \(z\), a walk through \(z\) changes either endpoint value. Every walk in the essential projection preserves its value. The raw instance is cycle-consistent and irreducible and its solutions are subdirect. To handle this loss of linkedness, choose a minimal infeasible set of scalar equations in a missing parameter fibre. In the subdirect branch of 41, the last equation gives a bridge from its prime-coordinate kernel to the chosen row incidence by Lemma 39. Transporting the coordinate difference along this bridge supplies the prime label needed for 44. In the covering branch, 41 already supplies the linked subinstance. Strict coherent weakenings pull back along both projections. [Boolean witness](ZhukCSP/DummyLinkedProjection.lean) · [Last scalar](ZhukCSP/MissingScalarIncidence.lean) · [Label](ZhukCSP/CoordinateBridgeLabel.lean) · [Classification](ZhukCSP/EssentialParameterFibres.lean)

**The nonlinear cut left open at this checkpoint.** The staged binary and relational central cuts follow from 43. The PC cut follows if its target has no proper geometric center, or if the prescribed value is itself a geometric central singleton. These cases cover all targets of size at most two under the driver’s binary-absorption exclusion. On the Boolean carrier the five-ary operation true at weights 2, 4 and 5 is a polynomially complete special WNU. It has no proper binary absorber or relational center, and both singletons are geometric centers. Thus the relational priority alone cannot establish geometric center-freeness of the quotient. For general carriers the precise residual case is a target with at least three elements, a proper geometric center, and a prescribed singleton that is not geometric central. Proving safety for the actual network in this case suffices by the checked equivalence. [Boolean comparison](ZhukCSP/BooleanCenterComparison.lean) · [Two-element result](ZhukCSP/TwoPointCentralPins.lean) · [Driver equivalence](ZhukCSP/MixedCenterPCCuts.lean)

On three elements, the remaining distinction is necessary even for the identity quotient. A seven-ary special WNU restricts to parity on the pair \(\{0,1\}\) and is near-unanimous on each pair containing 2. Three fixed constants expose a table selector, giving polynomial completeness. The algebra is binary-absorption-free and relational-center-free. Its singleton \(\{2\}\) is a geometric center. The affine pair prevents \(\{0\}\) from absorbing. Simplicity forces every nontrivial quotient to be an isomorphism, so every such quotient still has a proper geometric center. Consequently none of the three root steps of 43 can select a nonempty subset of the old PC cut \(\{0\}\). This is a statement about the two definitions of an eligible cut. General satisfiability preservation for that older PC case remains an additional theorem. [Algebra and selector](ZhukCSP/ThreeValuePCFactor.lean) · [Proof excluding every root step](ZhukCSP/ThreeValuePCCenters.lean)

At the Phase 12 checkpoint, a separate Lean run applied the structural proofs to the staged M5 interface. It discharged the linear law on every finite carrier and the nonlinear law on at most two values. The current merged source applies geometric priority at every size. [Assembly source](ZhukCSP/M5RestrictionBridge.lean) · [Historical audit](build/phase12-assembly.log)

The serial audit rebuilt all 524 package modules in about 12 minutes 13 seconds, including the axiom check. The package and umbrella contain 37,254 lines and 1,793 named theorems and lemmas. The 43 new library modules contribute 2,734 lines and 108 named proofs, with individual compile times of 1.22–3.56 seconds in this run. All 2,173 package axiom reports passed. The four numbered theorems and `free_parent_cover_step` each report exactly `[propext, Classical.choice, Quot.sound]`. The assembly check produced three further reports with the same dependencies. The build emitted zero errors and warnings, and a source scan of the package, audit and assembly found zero forbidden tokens. [Full audit](build/phase12-audit.log)

<details>
<summary>Phase 12 library modules and their named theorems</summary>

| Module | Lines | Theorems |
|---|---:|---|
| [BooleanCenterComparison](ZhukCSP/BooleanCenterComparison.lean) | 94 | `special`, `polynomially_complete`, `preserves_unequal`, `singleton_of_miss`, `binary_free`, `relational_free`, `singleton_geometric`, `different_center_tests` |
| [ClassForestWitnesses](ZhukCSP/ClassForestWitnesses.lean) | 75 | `in_top`, `forest_core_weak`, `pin_unused_roots` |
| [ClassMemberIncidences](ZhukCSP/ClassMemberIncidences.lean) | 80 | `core_pull`, `coreIncidence`, `parent_route`, `retained_at_failed_row` |
| [ClassWeakeningNetworks](ZhukCSP/ClassWeakeningNetworks.lean) | 66 | `ScopedSelection.core_solution`, `ranked_class_member` |
| [CoherentListWeakenings](ZhukCSP/CoherentListWeakenings.lean) | 75 | `core_assignment`, `raw_to_unique`, `raw_to_core` |
| [CoordinateBridgeLabel](ZhukCSP/CoordinateBridgeLabel.lean) | 44 | `coordinate_parent_step` |
| [DividingClassForest](ZhukCSP/DividingClassForest.lean) | 61 | `tree_test`, `forest_normal`, `forest_sd`, `branch_path`, `forest_to_bottom` |
| [DummyLinkedProjection](ZhukCSP/DummyLinkedProjection.lean) | 80 | `row_mem`, `constant_solution`, `original_linked`, `no_dummy`, `zero_essential`, `core_constant`, `walk_constant`, `core_unlinked`, `linkedness_lost` |
| [EmbeddedIncidences](ZhukCSP/EmbeddedIncidences.lean) | 83 | `hom`, `lift_at`, `split`, `connected` |
| [EmbeddedMarkedComponent](ZhukCSP/EmbeddedMarkedComponent.lean) | 51 | `copy_walk`, `linked`, `missing`, `mark_range` |
| [EssentialParameterFibres](ZhukCSP/EssentialParameterFibres.lean) | 67 | `essential_parameter_fibres` |
| [FailedClassMember](ZhukCSP/FailedClassMember.lean) | 69 | `failed_member` |
| [FreeParentCoverStep](ZhukCSP/FreeParentCoverStep.lean) | 60 | `DividingClassProblem.alternative`, `free_parent_cover_step` |
| [InfeasibleLinearMember](ZhukCSP/InfeasibleLinearMember.lean) | 43 | `infeasible_linear_member` |
| [LastClassOccurrence](ZhukCSP/LastClassOccurrence.lean) | 94 | `last_occurrence` |
| [LastPinBridgeRoute](ZhukCSP/LastPinBridgeRoute.lean) | 63 | `LastPin.route` |
| [LinearMemberAnchor](ZhukCSP/LinearMemberAnchor.lean) | 46 | `linear_member_anchor` |
| [ListParameterReduction](ZhukCSP/ListParameterReduction.lean) | 48 | `raw_parameter_fibres` |
| [ListScalarCharts](ZhukCSP/ListScalarCharts.lean) | 66 | `raw_scalar_fibres` |
| [LivePrunedClass](ZhukCSP/LivePrunedClass.lean) | 51 | `isolated_survives`, `live_pruned_class` |
| [MissingScalarIncidence](ZhukCSP/MissingScalarIncidence.lean) | 63 | `missing_scalar_incidence` |
| [MixedCenterPCCuts](ZhukCSP/MixedCenterPCCuts.lean) | 40 | `restriction_laws_iff_mixed_pc` |
| [OriginalClassIncidences](ZhukCSP/OriginalClassIncidences.lean) | 69 | `original_class_incidence` |
| [PartialParameterPins](ZhukCSP/PartialParameterPins.lean) | 48 | `partialBox_root` |
| [PolynomialCutFactors](ZhukCSP/PolynomialCutFactors.lean) | 107 | `polynomial_factor_pin`, `driver_pc_factor`, `pc_cut_at_factor`, `pc_cut_of_point_pins`, `restriction_laws_of_point_pins`, `restriction_laws_two_values` |
| [PrunedDividingParents](ZhukCSP/PrunedDividingParents.lean) | 75 | `pruned_dividing_parents` |
| [RawListScopes](ZhukCSP/RawListScopes.lean) | 51 | `hits_of_alternatives`, `raw_all_of_flatMap`, `raw_single_of_splice` |
| [RepeatedScopeLinkage](ZhukCSP/RepeatedScopeLinkage.lean) | 44 | `linked_core_of_essential_names` |
| [RestrictionStage](ZhukCSP/RestrictionStage.lean) | 78 | `cutStage_rows`, `cut_fibre_bounds`, `cut_side_of_step`, `local_cut_side`, `binary_cut_side`, `central_cut_side` |
| [ScopedClassFamily](ZhukCSP/ScopedClassFamily.lean) | 56 | `scoped_class_family`, `crucial_at_common_weakenings` |
| [ScopedForestCover](ZhukCSP/ScopedForestCover.lean) | 83 | `branchPort_injective`, `local_normal`, `branch_solution`, `local_solution` |
| [SelectedForestBranch](ZhukCSP/SelectedForestBranch.lean) | 74 | `repair_one_tree` |
| [SelectedTreeIncidence](ZhukCSP/SelectedTreeIncidence.lean) | 47 | `tree_incidence` |
| [SurvivingClassFamily](ZhukCSP/SurvivingClassFamily.lean) | 92 | `anchor_hom`, `ambient`, `box_live`, `family` |
| [SurvivingCoverSequence](ZhukCSP/SurvivingCoverSequence.lean) | 64 | `descend_marked_covers` |
| [SynchronizedMarkedAssembly](ZhukCSP/SynchronizedMarkedAssembly.lean) | 67 | `assemble_marked` |
| [Theorem41](ZhukCSP/Theorem41.lean) | 27 | `zhuk_41` |
| [Theorem42](ZhukCSP/Theorem42.lean) | 16 | `zhuk_42` |
| [Theorem43](ZhukCSP/Theorem43.lean) | 17 | `zhuk_43` |
| [Theorem44](ZhukCSP/Theorem44.lean) | 25 | `zhuk_44` |
| [ThreeValuePCCenters](ZhukCSP/ThreeValuePCCenters.lean) | 118 | `tag_property`, `relational_free`, `two_central`, `zero_not_central`, `zero_pin`, `identity_pc_cut`, `no_root_pc`, `zero_no_root` |
| [ThreeValuePCFactor](ZhukCSP/ThreeValuePCFactor.lean) | 79 | `special`, `polynomially_complete`, `exchange_closed`, `binary_free` |
| [TwoPointCentralPins](ZhukCSP/TwoPointCentralPins.lean) | 78 | `two_point_swap`, `two_point_central_pin` |

</details>

## Open items recorded at the Phase 12 checkpoint

| Milestone | Next module | Completion criterion |
|---|---|---|
| M2/M5 | IrreducibilityCheck | Implement the projected-subinstance test and its reductions with completeness and a cost bound. |
| M3/M5 | Fixed-template preprocessing | Compute the normalized operations and priority-aware witnesses for the fixed-template cut table. The finite classification and existence of the table are checked. |
| M4/M5 | PC cut under the older center priority | Prove `MixedCenterPCCuts` for the constant operation of the driver. This is equivalent to the remaining nonlinear contract at arity at least two. The linear contract is discharged. [Exact statement](ZhukCSP/MixedCenterPCCuts.lean) |
| M4, 2020 route | Subnetwork replacement in 9.9 | Discharge the high-rank central/PC pair condition on every reachable interior after private affine projections. This would give the ordinary ranked versions of the verified replacement and all-cut separation results for heterogeneous domains. |
| M4, 2020 route | NonuniformCover | Realize a reduced split witness at the first changed row for every eligible type, establish the PC shared-tail trace, and produce the boundary assignments and return bridge for each crossing or unmarked interface. Instantiate the two trace inclusions on the T2 split for 9.11. |
| M4, 2020 route | IncidenceCharacteristics | Prove the strict and weak characteristic inequalities, eventual stability, and friend replacement of 9.12 and 9.14. Combine the resulting genealogy and tagged overlap with 8.29 to obtain the crucial component of 9.6. |
| M4, 2020 route | NonlinearLifting | Obtain the anchored row bridges, weakened assignments and PC factor coverage on the selected component. Apply the linked and nonlinked branches to complete 9.7 and 5.5–5.6. |
| M4/M5, 2020 route | LinearQuotients and WeakenedFibres | Use the joint prime-kernel coordinates to construct the labelled relaxation of 9.15 on every relevant crucial instance and discharge the 5.7 lifting hypotheses. |
| M5 | Separate staged solver | The project reports 142 kernel-checked polynomial-solver modules in staging. The raw linear law is instantiated against the staged sources. Assembly still requires the remaining nonlinear PC case on arbitrary finite carriers. |
| M6 | Separate staging work | The project reports the hardness implication complete and independently kernel-checked in the separate staging tree. This audit covers the present checkout. |

**First remaining lemma for 9.9.** In a reachable joint history whose scoped interior rank meets or exceeds the bound for a call to 9.7, let the next reduction select minimal central blocks or eligible minimal PC blocks. For any variables $i,j$, find one solution of the parent interior whose values at $i,j$ both lie in the selected blocks. Different pairs may use different solutions. A rank-bounded surjective presentation supplies these witnesses in the cases above. A proof in the remaining heterogeneous cases feeds directly into the ordinary ranked 9.9 and the all-cut 9.5 argument. [Exact Lean hypothesis](ZhukCSP/JointCornerIteration.lean) · [Surjective criterion](ZhukCSP/RetainedInteriorReduction.lean)

**Next obligation for 9.13.** For the first feasible weakening of the copied component, find a moved anchor inside the selected reduced domain with the same tail and a bridge tuple on reduced values. Then verify the common-boundary lifts and star-pair data needed by the 8.23 bridge step. The characteristic and lifting obligations in the table still precede an unconditional 9.6 or 9.7. [Split formula](ZhukCSP/SplitCopiedAnchor.lean) · [Bridge hypotheses](ZhukCSP/KeyIncidenceBridge.lean) · [Zhuk, §9.2](https://arxiv.org/pdf/1704.01914)

The table and notes above are historical records from the Phase 12 checkpoint; all solver, linear-residual, hardness, and primitive-cost obligations for the assembled 2024-route dichotomy are closed in the opening sections, while the alternative 2020-route 9.9/9.13 items were superseded by the 2024 proof in Theorems 41–44.
