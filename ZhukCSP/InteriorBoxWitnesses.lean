import ZhukCSP.ExteriorStrategy

namespace ZhukCSP.StrategyStage

variable {V J A : Type} [Fintype V] [Nonempty V] [Fintype A]
    {U : J → Table V A} {T : StrategyStage V A m} {E : Domains V A}

/-- Pairwise feasibility is measured in the full interior solution relation
at the parent stage. Different pairs may use different solutions. -/
def PairHits (U : J → Table V A) (D E : Domains V A) :=
  ∀ i j, ∃ s, NetworkSolution U D s ∧ (i,s i) ∈ E ∧ (j,s j) ∈ E

omit [Fintype V] [Nonempty V] [Fintype A] in
theorem solution_pairHits (le : E ⊆ T.domains) {s} (h : NetworkSolution U E s) :
    PairHits U T.domains E :=
  fun i j => ⟨s,⟨fun v => le (h.1 v),h.2⟩,h.1 i,h.1 j⟩

omit [Fintype A] in
theorem subdirect_binary_hit (cl : ∀ r, (U r).CompatibleOn T.domains T.op)
    (sd : SolutionsSubdirect U T.domains) {t} (typed : ∀ v,
      BinaryBlock (singleAlg (T.op v)) t (domainFiber T.domains E v) Set.univ) :
    ∃ s, NetworkSolution U E s := by
  have each (v : V) : ∃ x ∈ tableSolutions U T.domains, x v ∈ domainFiber T.domains E v := by
    obtain ⟨a,ha⟩ := (typed v).inhabited
    obtain ⟨z,hz⟩ := solution_eval_onto sd v a
    exact ⟨z.val,z.property,(congrArg (· ∈ domainFiber T.domains E v) hz).mpr ha⟩
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨z,hz,_⟩ := each u
  obtain ⟨x,hx,pins⟩ := binary_absorbing_box (fun v => singleAlg (T.op v))
    (domainFiber T.domains E) (tableSolutions U T.domains) (fun _ => Set.univ)
    ⟨z,hz⟩ (fun _ _ _ => trivial) each (tableSolutions_closed cl) t (fun v => (typed v).absorbs)
  exact ⟨fun v => (x v).val,pins,hx⟩

/-- Central and PC feasibility in the subdirect interior reduces to unordered
pairs of pins. For a common binary absorber the coordinate witnesses suffice. -/
theorem subdirect_nonlinear_hit (cl : ∀ r, (U r).CompatibleOn T.domains T.op)
    (sd : SolutionsSubdirect U T.domains) {K : StrategyKind (m+2)} (nl : K ≠ .linear)
    (typed : ∀ v, K.Block (T.op v) (domainFiber T.domains E v))
    (pairs : K = .central ∨ K = .pc → PairHits U T.domains E) :
    ∃ s, NetworkSolution U E s := by
  classical
  let X := tableSolutions U T.domains
  let w := subOp (tableSolutions_closed cl)
  have hw : SpecialWNU w := special_wnu_subOp (special_wnu_pi T.special) _
  let ev (v : V) (x : X) := x.val v
  have hom (v) : AlgHom (singleAlg w) (singleAlg (T.op v)) (ev v) := fun _ _ => rfl
  have both (h : PairHits U T.domains E) (i j : V) :
      ∃ x : X, ev i x ∈ domainFiber T.domains E i ∧ ev j x ∈ domainFiber T.domains E j := by
    obtain ⟨s,hs,hi,hj⟩ := h i j
    exact ⟨⟨fromTuple s hs.1,hs.2⟩,hi,hj⟩
  have finish (h : ∃ x : X, ∀ i, ev i x ∈ domainFiber T.domains E i) :
      ∃ s, NetworkSolution U E s := by
    obtain ⟨x,hx⟩ := h
    exact ⟨fun v => (x.val v).val,hx,x.property⟩
  cases K with
  | binary t => exact subdirect_binary_hit cl sd typed
  | linear => exact (nl rfl).elim
  | central => exact finish (central_family_hit typed hom (both (pairs (.inl rfl))))
  | pc =>
    obtain ⟨v⟩ := ‹Nonempty V›
    have hit := both (pairs (.inr rfl))
    obtain ⟨x,_⟩ := hit v v
    let _ : Nonempty X := ⟨x⟩
    let _ := Fintype.ofFinite X
    apply finish
    apply pc_family_hit hw (C := fun i => ev i ⁻¹' domainFiber T.domains E i) _ hit
    intro i
    obtain ⟨y,hy,_⟩ := hit i i
    let _ : Nonempty (DomainAt T.domains i) := ⟨ev i y⟩
    have full : IsCentral (T.op i) (Set.range (ev i)) :=
      (Set.range_eq_univ.mpr (solution_eval_onto sd i)) ▸ central_univ (T.special i)
    exact StrategyKind.trace (K := .pc) (L := .central) (T.special i) hw (hom i)
      full (typed i) ⟨y,hy⟩

end ZhukCSP.StrategyStage
