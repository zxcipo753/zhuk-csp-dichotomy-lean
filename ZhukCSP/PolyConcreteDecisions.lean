import ZhukCSP.PolyTotalExamples

namespace ZhukCSP.PolyExamples

open Search PolyPreprocess

private def xor3 (x : Tuple (Fin 2) 3) := x 0+x 1+x 2

private theorem xor3_wnu : IsWNU xor3 := by
  unfold IsWNU Idempotent; decide +kernel

private def meet6 (x : Tuple (Fin 6) 2) := min (x 0) (x 1)

private theorem meet6_wnu : IsWNU meet6 := by
  unfold IsWNU Idempotent; decide +kernel

private instance (qs : Input n d) (w : Op (Fin d) a) : Decidable (Poly (templateOf qs) w) := by
  change Decidable (∀ r : Fin qs.length, ∀ x : Fin a → Tuple (Fin d) (qs.get r).arity,
    (∀ i, x i ∈ (qs.get r).rows) → (fun j => w (fun i => x i j)) ∈ (qs.get r).rows)
  infer_instance

-- Each regression includes the existence of its catalog.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2200000 in
theorem ternary_catalog_decision :
    ∃ C : PolyPreprocess.Catalog 2, ∃ cert : C.Valid (templateOf ternaryParity), runTables ternaryParity C cert = true := by
  have preserves : Poly (templateOf ternaryParity) xor3 := by
    decide +kernel
  obtain ⟨C,cert⟩ := catalog_for_wnu _ preserves xor3_wnu
  exact ⟨C,cert,total_ternary_parity C cert⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
theorem contradiction_catalog_decision :
    ∃ C : PolyPreprocess.Catalog 2, ∃ cert : C.Valid (templateOf parityTables), runTables parityTables C cert = false := by
  have preserves : Poly (templateOf parityTables) xor3 := by
    decide +kernel
  obtain ⟨C,cert⟩ := catalog_for_wnu _ preserves xor3_wnu
  exact ⟨C,cert,total_contradictory_parity C cert⟩

set_option maxRecDepth 32768 in
theorem mixed_catalog_decision :
    ∃ C : PolyPreprocess.Catalog 6, ∃ cert : C.Valid (templateOf crtTables), runTables crtTables C cert = true := by
  have preserves : Poly (templateOf crtTables) meet6 := by
    decide +kernel
  obtain ⟨C,cert⟩ := catalog_for_wnu _ preserves meet6_wnu
  exact ⟨C,cert,total_mixed_residues C cert⟩

/-- The public solver numbers the elements of the mixed product by their
residues modulo six. The inverse is the two-factor Chinese remainder map. -/
def residuePair : Fin 6 ≃ ZMod 2 × ZMod 3 where
  toFun x := (x.val,x.val)
  invFun y := ⟨(3*y.1.val+4*y.2.val)%6,Nat.mod_lt _ (by decide)⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem mixed_rows_iff (x : Fin 6) :
    (∀ j : Fin crtTables.length, (crtTables.get j).Satisfied (fun _ => x)) ↔
      residuePair x = (1,2) := by
  revert x
  unfold Table.Satisfied
  decide +kernel

theorem total_mixed_product :
    (∃ C : PolyPreprocess.Catalog 6, ∃ cert : C.Valid (templateOf crtTables),
      runTables crtTables C cert = true) ∧
      ∀ x : Fin 6, (∀ j : Fin crtTables.length, (crtTables.get j).Satisfied (fun _ => x)) ↔
        residuePair x = (1,2) :=
  ⟨mixed_catalog_decision,mixed_rows_iff⟩
end ZhukCSP.PolyExamples
