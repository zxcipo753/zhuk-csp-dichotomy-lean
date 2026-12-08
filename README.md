# Bulatov–Zhuk Finite-Domain CSP Dichotomy Theorem in Lean 4

A self-contained Lean 4.35.0 formalization of the finite-domain Constraint Satisfaction Problem (CSP) dichotomy theorem (Feder–Vardi conjecture; proved by Bulatov 2017 and Zhuk 2017/2020/2024, with the algebraic hardness direction by Bulatov–Jeavons–Krokhin 2005).

## Headline Theorem

In [`ZhukCSP/Dichotomy.lean`](ZhukCSP/Dichotomy.lean), `ZhukCSP.csp_dichotomy` proves that for **every** finite relational template `T : Template S A` (`[Fintype A]`, finite signature `S` with arbitrary natural arities) and **every** symbol numbering `symbols : Fin t ≃ S.Sym` on stored-row inputs `Vector (PolyExplicit.Row symbols n) m`:

1. **Stored NP membership (`Stored.HasStoredNPCertificate symbols T`):** every template has an explicit deterministic certificate verifier accepting a length-`n` carrier-index certificate in at most `2 + m * (B.rowBound + 6)` bounded-word `Prim` operations.
2. **Tractability branch (`HasWNU T ∧ HasStoredPrimPolynomialDecision symbols T`):** if `T` admits a weak near-unanimity (WNU) polymorphism (shown in [`ZhukCSP/WNUCore.lean`](ZhukCSP/WNUCore.lean) to be equivalent to an idempotent WNU on a core retract), then there exist a fixed deterministic program `P : Stored.DecisionProgram symbols` (using the `.linear` residual throughout, with zero `Classical` calls and zero assignment-search fallbacks) and template-only constants `C, E : Nat` such that for all `n, m` and all stored-row vectors `rows`:
   - `(P.solve rows).1 = true ↔ Solvable T (PolyExplicit.instanceOf rows)`, and
   - `(P.solve rows).2 ≤ C * (n + m + 1)^E` genuine `Prim` operations.
3. **Hardness branch (`¬ HasWNU T ∧ HasStoredLinearClauseReduction symbols T`):** if `T` admits no WNU polymorphism, then for every numbering of the eight signed 3-SAT clause symbols there exists a fixed stored-row compiler `K` reducing stored signed 3-SAT to `T` with linear output dimension (`n * K.dim + (n + m) * K.aux + 1 + K.pins`), linear output row count (`(n + m) * K.width + K.factCount`), and at most `K.coefficient * (n + m + 1)` bounded-word `Prim` operations. (NP-completeness follows via the external classical theorem that signed 3-SAT is NP-complete.)

### Encoding & Complexity Model Qualification

- **Explicit-variable input convention:** the bound `C * (n + m + 1)^E` is polynomial in encoded input length under the standard explicit-variable CSP encoding where all `n` declared variables (`Fin n`) and `m` stored rows are represented explicitly (`Θ(n + m)` words). Because the stored driver allocates an `n`-entry domain board upfront (even when `m = 0`), a compact binary-header encoding declaring `n = 2^k` isolated variables would require preprocessing to renumber occurring variables and check empty-carrier feasibility separately.
- **Bounded-word `Prim` model:** [`ZhukCSP/PrimTime.lean`](ZhukCSP/PrimTime.lean) counts numeric loads, comparisons, arithmetic, vector indexing and construction, tags, branches, and loop control with zero assigned block prices. On explicit instances, addresses have `O(log(n + m + 2))` bits and the inspected operations admit polynomial bit-cost simulation; the linear verifier and reduction bounds are **bounded-word operation bounds** rather than exact logarithmic-overhead bit-cost bounds.
- **Why stored rows (`PolyExplicit.Row`) rather than functional scopes:** [`ZhukCSP/AtomScopeLowerBound.lean`](ZhukCSP/AtomScopeLowerBound.lean) formally proves an adaptive bit-probe lower bound showing that higher-order Lean function scopes `Fin k → Fin n` can hide arbitrary parity computations and therefore cannot admit a template-only primitive time bound.
- **Earlier implementations retained for comparison:** `csp_dichotomy_ledger` (catalog-ledger cost model) and `finite_stored_domain_correct` (`.search`-fallback correctness) remain in [`ZhukCSP/Dichotomy.lean`](ZhukCSP/Dichotomy.lean) and are explicitly labeled as superseded by `finite_stored_tractable` and `csp_dichotomy`.

## Proof Architecture & Literature Counterexamples

The formalization combines:

- **Algebraic classification & normalization:** core retraction, WNU-to-special-WNU normalization, Barto–Kozik absorption, Zhuk's four-type domain classification (binary absorption, geometric center, polynomially complete quotient, prime-field affine quotient — proved directly without formalizing Rosenberg's classification).
- **Structural restriction laws (Zhuk 2024 route):** Theorems 41–44 of Zhuk (*A simplified proof of the CSP Dichotomy Conjecture and XY-symmetric operations*, `arXiv:2404.01080v2`) via natural-number domain-mass induction, discharging both `nonlinearSafeRestriction` and `linearWeakeningLaw` unconditionally for all finite carriers ([`ZhukCSP/M5RestrictionBridge.lean`](ZhukCSP/M5RestrictionBridge.lean)).
- **Executable polynomial algorithm:** `Prim`-counted cycle consistency, connected-component flood, irreducibility projections, fixed-template weakening tables, and mixed-prime Gaussian residual learning (`≤ n * log₂(d) + 1` rounds per level).
- **Algebraic hardness:** Taylor/WNU equivalence, finite polymorphism–invariant duality, pp-interpretation of positive exact-one and signed 3-SAT, pin removal via core automorphisms, and frozen linear-time stored compiler.

### Four Machine-Checked Examples & Repairs Relevant to the Literature

1. **Zhuk 2020 (`arXiv:1704.01914v11`, domain-size induction around Theorem 9.9):** [`ZhukCSP/PrivateAffineProjection.lean`](ZhukCSP/PrivateAffineProjection.lean) exhibits a private projection in the affine plane over `𝔽₂` that retains the plane while introducing a proper line, showing that the distinct-shape rank increases (motivating the pivot to Zhuk 2024's domain-mass induction).
2. **Zhuk 2024 (`arXiv:2404.01080v2`, Lemma 19):** [`ZhukCSP/BinaryProjectionExample.lean`](ZhukCSP/BinaryProjectionExample.lean) shows two Boolean pins with independent binary-absorbing terms can project to a singleton with no common binary-absorbing term (repaired via ordinary absorption in [`ZhukCSP/CentralBoxes.lean`](ZhukCSP/CentralBoxes.lean)).
3. **Zhuk 2024, Lemma 34(p):** [`ZhukCSP/ConnectedRowExample.lean`](ZhukCSP/ConnectedRowExample.lean) shows a single row of two independent equality pairs is connected and linked without the proposed prime incidence label (repaired on essential critical rows in [`ZhukCSP/CriticalRowBridges.lean`](ZhukCSP/CriticalRowBridges.lean)).
4. **Zhuk 2024, Lemmas 84 & 86(3):** [`ZhukCSP/ReversedDifferenceBridge.lean`](ZhukCSP/ReversedDifferenceBridge.lean) gives a symmetric bridge over `ℤ/3ℤ` relating opposite differences and omitting `(1, 0, 1, 0)`, which every single-chart equal-difference relation contains (repaired via squaring `H ∘ Hᵀ` and chart isomorphism in [`ZhukCSP/AffineBridgeDifferences.lean`](ZhukCSP/AffineBridgeDifferences.lean)).

See [`BLUEPRINT.md`](BLUEPRINT.md) for the full module-by-module proof map and concrete kernel-checked runtime examples.

## Kernel Verification

- **Toolchain:** Lean `4.35.0`, Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size:** **725 library modules + umbrella** (`726` modules + `Audit.lean`), **61,414 lines** of Lean 4 code written directly on Mathlib (no external third-party Lean CSP packages imported), **3,132 named theorems and lemmas**.
- **Lean audit (`python3 build.py --audit`):** **8,951** axiom reports covering all **6,615** public theorem constants; **0** errors, **0** warnings (`-DwarningAsError=true`), **0** forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial`); exact axiom union `{propext, Classical.choice, Quot.sound}`.
- **Independent external kernel replay (`lean4export 3.1.0` → `nanoda_bin 0.4.19`, single-threaded, `unpermitted_axiom_hard_error = true`, excluding `Lean.trustCompiler`):**
  - All **7,269** public and private theorem constants exported as roots (`640,502,827` bytes, export SHA-256 `ecc3821a7c49213cf7cdb6f7a1fbaa82bc0098cbbe646fe1fe64de8d1d18a7be`).
  - **43,428 declarations checked with 0 errors** (`23.07 s` export, `33.41 s` checking).
  - Erased-code IR traversal across the stored decision program, verifier, and compiler resolves all **1,566** reachable runtime functions with zero unresolved references, zero `Classical` calls, and zero catalog-ledger calls; restricting to the selected `.linear` interpreter and its recursive driver reaches **1,314** runtime functions with zero assignment-search, `Classical`, or catalog-ledger calls.
  - Full export root list, SHA-256 digests, and replay command are archived in [`verification/final-dichotomy-kernel.log`](verification/final-dichotomy-kernel.log).

## Reproduction

Set `MATHLIB_ROOT` to a precompiled Lean `4.35.0` Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (default `~/.cache/lean-research/4.35.0/mathlib4`):

```bash
python3 build.py --audit
```

To replay the external `nanoda_bin` kernel check after building, follow the exact replay procedure at the bottom of [`verification/final-dichotomy-kernel.log`](verification/final-dichotomy-kernel.log).

## License

Distributed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).

## Author Contributions and Use of AI

Qian Peng and Peiwei Wu conceived the research program, posed the formalization target, directed the proof architecture, and take responsibility for the content of the repository. AI assistants (Codex and Antigravity) contributed to proof exploration, Lean 4 formalization, verification scripting, and documentation drafting.
