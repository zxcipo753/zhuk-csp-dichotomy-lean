import ZhukCSP.AttachedPCBranches
import ZhukCSP.MaximalPCStructuralAlternative
import ZhukCSP.UniformCoverScopes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- Theorem 42 follows from the free-parent construction in Theorem 41.
The maximal covering may have repeated variables, arbitrarily many copies
of the pinned variable, and rows with dummy columns. -/
theorem theorem42_from_free_parent (build : UniformFreeParentStep m A)
    [∀ v, Nonempty (DomainAt S.domains v)] (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) (irr : Irreducible net S.domains) (u : V)
    (C : Subalg (domainAlg S.special u)) (edge : Step (.factor .pc) C (Subalg.full _))
    (old : (tableSolutions net S.domains).Nonempty) : ∃ x ∈ tableSolutions net S.domains, x u ∈ C.elts := by
  classical
  obtain ⟨σ,step⟩ := edge
  obtain ⟨G,ker,ty,bound,fr,q0,cls⟩ := step.2
  obtain ⟨free,star⟩ := root_factor_data G bound fr
  let key (a : A) := if h : (u,a) ∈ S.domains then G.map ⟨a,h⟩ else q0
  have read (a : DomainAt S.domains u) : key a.val = G.map a := dite_eq_left a.property
  let K := CompatibleCover.identity cl
  by_contra absent
  have no : q0 ∉ K.spectrum u key := by
    intro h
    obtain ⟨s,sol,e⟩ := (CompatibleCover.identity_spectrum cl u key q0).mp h
    let x : DomainAssignment S.domains := fun v => ⟨s v,sol.1 v⟩
    exact absent ⟨x,sol.2,(Set.ext_iff.mp cls _).mpr ⟨trivial,(read (x u)).symm.trans e⟩⟩
  have proper : K.spectrum u key ≠ Set.univ := fun e => no (Set.eq_univ_iff_forall.mp e q0)
  obtain ⟨M,inc,np,maximal⟩ := CompatibleCover.maximal_spectrum u key K proper
  let L := M.uniqueScopes
  have same : L.spectrum u key = M.spectrum u key := M.unique_spectrum u key
  obtain ⟨q,missing⟩ := Classical.not_forall.mp (fun full => np (Set.eq_univ_iff_forall.mpr full))
  have out : q ∉ L.spectrum u key := fun h => missing (same ▸ h)
  have lx : (L.spectrum u key).Nonempty := by
    obtain ⟨x,hx⟩ := old
    exact ⟨key (x u).val,same.symm ▸ inc ((CompatibleCover.identity_spectrum cl u key _).mpr
      ⟨x.values,⟨fun v => (x v).property,hx⟩,rfl⟩)⟩
  obtain ⟨B,pin,fibre⟩ := parallel_pc_fibre step G ker q
  have eqn a : a ∈ B.elts ↔ key a.val = q := (fibre a).trans (by rw [read])
  obtain ⟨H,lin | comp⟩ := pc_attachment_alternative build cl cc irr L
    (fun r => (M.child r).unique_injective M.domains) u pin key q eqn old out
  · obtain ⟨sd,r,i,R,linear⟩ := lin
    exact H.connected_pc_impossible cc.1 pin eqn sd lx r i R linear
  · obtain ⟨Ω,P,conn,lk,miss⟩ := comp
    exact H.covered_pc_impossible cc ty star free read lx out (fun N le strict =>
      maximal N (same ▸ le) (same ▸ strict)) Ω P conn lk miss

end ZhukCSP.Simplified
