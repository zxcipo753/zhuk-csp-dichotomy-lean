import ZhukCSP.BoundaryStrategyStages

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Fintype A]
    {S F : StrategyStage V A m} {H : StrategyStage V A m → Prop} {R : Set (P → A)} {label : P → V}
    {O : Set P} [Nonempty O]

/-- The exposed three-copy witness in the starting projection gives an old
solution in the prescribed final classes after a nonlinear prefix. Each of
the three rows can use its own private-variable assignment. -/
theorem nonlinear_prefix_boundary_corner (p : NonlinearPrefix H S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    {C : (i : O) → Set (DomainAt F.domains (label i.val))} (lin : ∀ i, LinearStrategyBlock (F.op _) (C i))
    (a : (i : O) → DomainAt F.domains (label i.val)) (pins : ∀ i, a i ∈ C i)
    {cut : Set O} (corner : (fun i => (a i).val) ∈ cornerExtension cut (S.boundaryAt R label O)) :
    ∃ x ∈ R, S.Fits label x ∧ F.Pinned label O C x := by
  classical
  let := Fintype.ofFinite O
  let q := p.markInside (Inside.refl S)
  have hs : H S := (p.projected R label O).toPrefix.first
  obtain ⟨b,first,middle,lastRow⟩ := corner
  obtain ⟨z,hz,fit,eqn⟩ := middle
  have sb (i : O) : (label i.val,b i) ∈ S.domains := eqn i ▸ fit i.val
  have middle' : b ∈ S.boundaryAt R label O := ⟨z,hz,fit,eqn⟩
  obtain ⟨d,hit,inC⟩ := zhuk_8_28_nonlinear_prefix q
    (fun T t => boundaryAt_subdirect t.2 (sd T t.1) O)
    (fun _ t => boundaryAt_closed t.2 (cl S hs) O)
    lin a pins sb first middle' lastRow
  obtain ⟨x,hx,fx,ext⟩ := hit
  exact ⟨x,hx,fx,fun i => ⟨d i,inC i,(ext i).symm⟩⟩

/-- The affine extension in Case 2 of 9.9 for arbitrary binary, central
and PC history. The hypothesis on the three rows is entirely at the initial
boundary projection. All exposed prime classes and the actual subdirect
solution projections on the hidden variables are obtained simultaneously. -/
theorem case_two_nonlinear_history (p : NonlinearPrefix H S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    (bf : ∀ i, BinaryFree (singleAlg (F.op (label i))))
    (a : (i : O) → DomainAt F.domains (label i.val)) {cut : Set O}
    (corner : (fun i => (a i).val) ∈ cornerExtension cut (S.boundaryAt R label O)) :
    ∃ B : (i : P) → Set (DomainAt F.domains (label i)),
      (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (F.op _) (B i)) ∧
      (∀ i : O, B i.val = {b | (primeKernel (F.op _)).r b (a i)}) ∧
      ∀ i b, b ∈ B i ↔ ∃ x : (j : P) → DomainAt F.domains (label j),
        (fun j => (x j).val) ∈ R ∧ (∀ j, x j ∈ B j) ∧ x i = b := by
  let : Nonempty P := ⟨(Classical.choice (inferInstance : Nonempty O)).val⟩
  let C (j : O) := {b | (primeKernel (F.op (label j.val))).r b (a j)}
  have pin (j) : a j ∈ C j := (primeKernel _).refl _
  have minC (j) : Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (F.op _) U) (C j) :=
    (minimal_linear_iff_class (F.special _).1.2.1 _ (pin j)).mpr rfl
  exact projected_linear_extension (p.projected R label O) sd cl bf minC
    (nonlinear_prefix_boundary_corner p sd cl (fun j => (minC j).1.2) a pin corner)

end ZhukCSP.StrategyStage
