import ZhukCSP.Theorem42From41

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A]
    {S : StrategyStage V A m} {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- The BA and central conclusions of Theorem 43 at the original domains.
Scope normalization retains all solutions, so repeated variables and dummy
columns in the original tables are allowed. -/
theorem local_root_pin_of_free_parent (build : FreeParentCoverStep S)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (u : V) (C : Subalg (domainAlg S.special u))
    {t : LocalType} (kind : t = .ba ∨ t = .central) (step : Step (.localStep t) C (Subalg.full _))
    (old : (tableSolutions net S.domains).Nonempty) : ∃ x ∈ tableSolutions net S.domains, x u ∈ C.elts := by
  classical
  let L := (CompatibleCover.identity cl).uniqueScopes
  let _ := L.finiteRows
  let _ : Fintype L.Rows := Fintype.ofFinite L.Rows
  obtain ⟨s,ss⟩ := old
  have sol : NetworkSolution net S.domains s.values := ⟨fun v => (s v).property,ss⟩
  obtain ⟨cyc,irred⟩ := L.map.inherits_of_solution cc irr sol
  have full := full_box_domains S
  obtain ⟨x,sx,_,pin⟩ := ranked_local_pin (S := S) (net := L.child) (fun r => (net r).unique_injective S.domains)
    L.closed cyc irred (fun v => Subalg.full _) (fun _ => .refl _) (full.symm ▸ cyc.1) kind step
    ⟨s,(L.map.solution sol).2,fun _ => trivial⟩ (structure_below_of_free_parent build _)
  exact ⟨x,fun r => ((net r).unique_solution _ x.values (fun v => (x v).property)).mp (sx r),pin⟩

/-- The full safe-restriction equivalence of 43, conditional only on the
free-parent structural construction of 41. -/
theorem theorem43_from_free_parent (build : UniformFreeParentStep m A)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (u : V) (C : Subalg (domainAlg S.special u)) {t : StrongType}
    (kind : t = .localStep .ba ∨ t = .localStep .central ∨ t = .factor .pc) (step : Step t C (Subalg.full _)) :
    (tableSolutions net S.domains).Nonempty ↔ ∃ x ∈ tableSolutions net S.domains, x u ∈ C.elts := by
  refine ⟨fun old => ?_,fun ⟨x,sx,_⟩ => ⟨x,sx⟩⟩
  rcases kind with rfl | rfl | rfl
  · exact local_root_pin_of_free_parent (build S) cl cc irr u C (Or.inl rfl) step old
  · exact local_root_pin_of_free_parent (build S) cl cc irr u C (Or.inr rfl) step old
  · exact theorem42_from_free_parent build cl cc irr u C step old

end ZhukCSP.Simplified
