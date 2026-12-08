import ZhukCSP.MixedMinimalStrategies

namespace ZhukCSP

/-- Common-term binary boxes on a support tree have a nonempty absorbing
projection. One-consistency supplies a row through each prescribed occurrence. -/
theorem SupportTree.binary_box_projection {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) k} (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    {t : Term (oneOpSig k) (Fin 2)} {C : ∀ v, Set (DomainAt D v)}
    (block : ∀ v, BinaryBlock (singleAlg (w v)) t (C v) Set.univ) {v} (T : SupportTree net v) :
    BinaryBlock (singleAlg (w v)) t (coord T.root T.label_root '' T.box C) Set.univ := by
  classical
  let := Fintype.ofFinite T.Pos
  have each (p : T.Pos) : ∃ z ∈ T.relation D, z p ∈ C (T.label p) := by
    obtain ⟨a,ha⟩ := (block (T.label p)).inhabited
    obtain ⟨z,e⟩ := T.coord_onto one p rfl a
    exact ⟨z.val,z.property,(show z.val p = a from e) ▸ ha⟩
  obtain ⟨a,ha,_⟩ := each T.root
  obtain ⟨x,hx,all⟩ := binary_absorbing_box (fun p => singleAlg (w (T.label p))) (fun p => C (T.label p))
    (T.relation D) (fun _ => Set.univ) ⟨a,ha⟩ (fun _ _ _ => trivial) each (T.relation_closed cl) t
    (fun p => (block _).absorbs)
  exact binary_term_image (T.coord_hom cl T.root T.label_root) (T.coord_onto one T.root T.label_root)
    (binary_term_box (fun p => T.coord_hom cl p rfl) (fun p => block (T.label p)) ⟨⟨x,hx⟩,all⟩)

/-- A one-consistent minimal binary refinement below arbitrary prescribed
common-term blocks on many-sorted domains. -/
theorem minimal_binary_domain_box {J : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) k}
    (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    {t : Term (oneOpSig k) (Fin 2)} {C : ∀ v, Set (DomainAt D v)}
    (block : ∀ v, BinaryBlock (singleAlg (w v)) t (C v) Set.univ) :
    ∃ E, StrategyReduction net D (fun v U => BinaryBlock (singleAlg (w v)) t U Set.univ) E ∧
      (∀ v, domainFiber D E v ⊆ C v) ∧ ∀ v,
      Minimal (fun U => BinaryBlock (singleAlg (w v)) t U Set.univ) (domainFiber D E v) := by
  classical
  choose U le minU using fun v => exists_minimal_subset (P := fun B => BinaryBlock (singleAlg (w v)) t B Set.univ) (block v)
  let E := enforce net (boxDomains D U)
  have red : StrategyReduction net D (fun v B => BinaryBlock (singleAlg (w v)) t B Set.univ) E :=
    enforce_box_reduction (net := net) U (fun _ T => by
      have h := T.binary_box_projection one cl (fun v => (minU v).1)
      exact ⟨h.inhabited,h⟩)
  have eqn (v) : domainFiber D E v = U v := by
    have sub : domainFiber D E v ⊆ U v := fun a ha => (mem_boxDomains a).mp ((enforce_spec net _).1 ha)
    exact Set.Subset.antisymm sub ((minU v).2 (red.typed v) sub)
  exact ⟨E,red,fun v => eqn v ▸ le v,fun v => eqn v ▸ minU v⟩

end ZhukCSP
