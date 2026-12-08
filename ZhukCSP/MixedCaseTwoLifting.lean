import ZhukCSP.Theorem828
import ZhukCSP.CaseTwoLifting

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Fintype A]
    {S F : StrategyStage V A m} {H : StrategyStage V A m → Prop} {R : Set (P → A)} {label : P → V}

theorem Prefix.markInside (p : Prefix H S F) {J} (inc : S.Inside J) :
    Prefix (fun U => H U ∧ U.Inside J) S F := by
  induction p with
  | nil U h => exact .nil U ⟨h,inc⟩
  | cons h e _ ih => exact .cons ⟨h,inc⟩ e (ih (e.toInside.trans inc))

/-- A corner in the original boundary projection yields an old feasible
row satisfying all final affine pins after any mixed history. -/
theorem mixed_prefix_boundary_corner (p : Prefix H S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : S.ClosedAt label R)
    {O : Set P} {C : (i : O) → Set (DomainAt F.domains (label i.val))}
    (lin : ∀ i, LinearStrategyBlock (F.op _) (C i))
    (a : (i : O) → DomainAt F.domains (label i.val)) (pins : ∀ i, a i ∈ C i)
    {cut : Set O} (corner : (fun i => (a i).val) ∈ cornerExtension cut (S.boundaryAt R label O)) :
    ∃ x ∈ R, S.Fits label x ∧ F.Pinned label O C x := by
  classical
  let := Fintype.ofFinite O
  obtain ⟨b,first,mid,last⟩ := corner
  obtain ⟨z,hz,fit,e⟩ := mid
  obtain ⟨d,⟨x,hx,fx,ext⟩,hd⟩ := zhuk_8_28 (p.markInside (Inside.refl S))
    (fun T t => boundaryAt_subdirect t.2 (sd T t.1) O)
    (boundaryAt_closed (Inside.refl S) cl O) lin a pins (fun i => e i ▸ fit i.val) cut first ⟨z,hz,fit,e⟩ last
  exact ⟨x,hx,fx,fun i => ⟨d i,hd i,(ext i).symm⟩⟩

/-- The full set of rows surviving the affine choice is precisely the set
of old rows that meet the exposed classes. This equality is needed to
continue a projected history across another affine step. -/
theorem case_two_exact_box {O : Set P} [Nonempty P] (p : ProjectedPrefix H R label O S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    (bf : ∀ i, BinaryFree (singleAlg (F.op (label i))))
    (a : (i : O) → DomainAt F.domains (label i.val)) {cut : Set O}
    (corner : (fun i => (a i).val) ∈ cornerExtension cut (S.boundaryAt R label O)) :
    ∃ B : (i : P) → Set (DomainAt F.domains (label i)),
      (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (F.op _) (B i)) ∧
      (∀ i : O, B i.val = {b | (primeKernel (F.op _)).r b (a i)}) ∧
      (∀ x : (i : P) → DomainAt F.domains (label i), (fun i => (x i).val) ∈ R →
        ((∀ i, x i ∈ B i) ↔ ∀ i : O, (primeKernel (F.op _)).r (x i.val) (a i))) ∧
      ∀ i b, b ∈ B i ↔ ∃ x : (j : P) → DomainAt F.domains (label j),
        (fun j => (x j).val) ∈ R ∧ (∀ j, x j ∈ B j) ∧ x i = b := by
  let C (j : O) := {b | (primeKernel (F.op (label j.val))).r b (a j)}
  have pin (j) : a j ∈ C j := (primeKernel _).refl _
  have minC (j) : Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (F.op _) U) (C j) :=
    (minimal_linear_iff_class (F.special _).1.2.1 _ (pin j)).mpr rfl
  have old := mixed_prefix_boundary_corner p.toPrefix sd (cl _ p.toPrefix.first)
    (fun i => (minC i).1.2) a pin corner
  obtain ⟨y,hy,fy,py⟩ := p.pinned_final sd cl (L := .linear)
    (fun i => (minC i).1.2.sumFiber (F.special _).1.2.1 (minC i).1.1) old
  have hit : ∃ x : (i : P) → DomainAt F.domains (label i), (fun i => (x i).val) ∈ R ∧ ∀ j : O, x j.val ∈ C j := by
    refine ⟨fromTuple y fy,hy,fun j => ?_⟩
    obtain ⟨c,hc,e⟩ := py j
    exact (show c = fromTuple y fy j.val from Subtype.ext e) ▸ hc
  have onto : CoordinateSubdirect {x : (i : P) → DomainAt F.domains (label i) | (fun i => (x i).val) ∈ R} := by
    intro i b
    obtain ⟨x,hx,fit,e⟩ := (sd _ p.toPrefix.last).2 i b
    exact ⟨fromTuple x fit,hx,Subtype.ext e⟩
  exact linear_hidden_domain_extension (cl _ p.toPrefix.last) onto (fun i => (F.special _).1.2.1) bf O C minC hit

/-- Case 2 of 9.9, the affine extension of the subnetwork strategy.
Linear steps use the hidden projections prescribed by condition (2) of
the paper. The exposed classes and every hidden projection are realized. -/
theorem case_two_mixed_history {O : Set P} [Nonempty P] (p : ProjectedPrefix H R label O S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    (bf : ∀ i, BinaryFree (singleAlg (F.op (label i))))
    (a : (i : O) → DomainAt F.domains (label i.val)) {cut : Set O}
    (corner : (fun i => (a i).val) ∈ cornerExtension cut (S.boundaryAt R label O)) :
    ∃ B : (i : P) → Set (DomainAt F.domains (label i)),
      (∀ i, (B i).Nonempty ∧ LinearStrategyBlock (F.op _) (B i)) ∧
      (∀ i : O, B i.val = {b | (primeKernel (F.op _)).r b (a i)}) ∧
      ∀ i b, b ∈ B i ↔ ∃ x : (j : P) → DomainAt F.domains (label j),
        (fun j => (x j).val) ∈ R ∧ (∀ j, x j ∈ B j) ∧ x i = b := by
  obtain ⟨B,typed,vis,_,proj⟩ := case_two_exact_box p sd cl bf a corner
  exact ⟨B,typed,vis,proj⟩

end ZhukCSP.StrategyStage
