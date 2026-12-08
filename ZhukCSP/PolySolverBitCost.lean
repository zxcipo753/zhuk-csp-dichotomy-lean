import ZhukCSP.PolySolve

namespace ZhukCSP.PolySolve

open PolyMeter

def bitConstant {S : Signature} (C : PolyPreprocess.Catalog d) (_ : Template S (Fin d)) :=
  vocabulary S*readRate d (signatureArity S) + constant C (signatureArity S)

theorem run_bits {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (valid : C.Valid T)
    (I : Instance S (Fin n)) (rows : List I.Row) :
    (run T rel C valid I rows).2 ≤ bitConstant C T*(n+rows.length+1)^(exponent d (signatureArity S)) := by
  let k := signatureArity S
  have ar := compiled_arity T rel I rows
  have search := measured_cost C valid _ Finset.univ ar
  have reads := input_cost T rel I rows
  have grow : (n+rows.length+1)^2 ≤ (n+rows.length+1)^(exponent d k) :=
    Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by unfold exponent; omega)
  have rs := Nat.mul_le_mul_left (readRate d k) grow
  simp only [compileInstance,List.length_map] at search
  unfold run bitConstant
  simp only [input_result,input_scale,add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (reads.trans rs)) search

/-- For the given catalog the decision and ledger come from the same run.
The coefficient and exponent depend only on the template and its catalog. -/
theorem decide_and_charged_cost {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    (C : PolyPreprocess.Catalog d) (cert : C.Valid T)
    (I : Instance S (Fin n)) (rows : List I.Row) (covers : ∀ j, j ∈ rows) :
    (decide T rel C cert I rows = true ↔ Solvable T I) ∧
    (run T rel C cert I rows).2 ≤ bitConstant C T*(n+rows.length+1)^(exponent d (signatureArity S)) :=
  ⟨decide_iff T rel C cert I rows covers,run_bits T rel C cert I rows⟩

/-- The vocabulary, its operation table and the catalog are fixed before
an instance is supplied. The bit count is the second projection of the
same run that returns the decision. Fibre queries and component row
pullbacks evaluate coordinates through stored Gaussian instructions.
The ledger still uses block prices for input callbacks, other table
routines and child preparation. -/
theorem poly_bit_complexity {S : Signature} (T : Template S (Fin d)) (rel : ∀ r, DecidablePred (T.rel r))
    {w : Op (Fin d) m} (poly : Poly T w) (wnu : IsWNU w) :
    ∃ C : PolyPreprocess.Catalog d, ∃ cert : C.Valid T, ∃ c e : Nat,
      e = exponent d (signatureArity S) ∧
      (∀ {n} (I : Instance S (Fin n)) (rows : List I.Row), (∀ j, j ∈ rows) →
          (decide T rel C cert I rows = true ↔ Solvable T I) ∧
          (run T rel C cert I rows).2 ≤ c*(n+rows.length+1)^e) := by
  obtain ⟨C,cert⟩ := PolyPreprocess.catalog_for_wnu T poly wnu
  exact ⟨C,cert,bitConstant C T,_,rfl,fun I rows covers =>
    decide_and_charged_cost T rel C cert I rows covers⟩

end ZhukCSP.PolySolve
