import ZhukCSP.LivePrunedClass
import ZhukCSP.SurvivingDividingClass
import ZhukCSP.CrucialStructureRank
import ZhukCSP.StrongTreeClosure

namespace ZhukCSP.Simplified

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq V]
    {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}

/-- Every surviving anchor class yields a strictly smaller strong box on
the original variables. The class may differ from the initially chosen pin. -/
theorem pruned_dividing_parents (cl : ∀ r, (N r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent N S.domains) (nf : ¬ Fragmented N)
    (B : ∀ v, Subalg (domainAlg S.special v)) (root : ∀ v, Strong (B v) (Subalg.full _))
    (one : OneConsistent N (boxDomains S.domains (fun v => (B v).elts)))
    {z t σ} {C : Subalg (domainAlg S.special z)} (edge : StepAt (.factor t) σ C (B z))
    (q : Quotient σ.toSetoid)
    (hit : ∃ a, (z,a) ∈ enforce N (Synchronized.anchorBox
      (boxDomains S.domains (fun v => (B v).elts)) z (anchorCode S z σ) q)) :
    ∃ U : ∀ v, Subalg (domainAlg S.special v),
      boxDomains S.domains (fun v => (U v).elts) = enforce N (Synchronized.anchorBox
        (boxDomains S.domains (fun v => (B v).elts)) z (anchorCode S z σ) q) ∧
      (∀ v, Strong (U v) (B v)) ∧
      reductionMass (boxDomains S.domains (fun v => (U v).elts)) <
        reductionMass (boxDomains S.domains (fun v => (B v).elts)) := by
  classical
  let key := anchorCode S z σ
  let D := boxDomains S.domains (fun v => (B v).elts)
  let E := Synchronized.anchorBox D z key q
  have spec := enforce_spec N E
  have live (v) : ∃ a, (v,a) ∈ D := by
    obtain ⟨a,ha⟩ := (B v).live
    exact ⟨a.val,(mem_boxDomains a).mpr ha⟩
  have allLive := live_pruned_class one live nf z key q hit
  obtain ⟨a,ha⟩ := hit
  obtain ⟨da,atq⟩ := (Synchronized.mem_anchorBox z key _ _).mp (spec.1 ha)
  let b : DomainAt S.domains z := ⟨a,(Finset.filter_subset ..) da⟩
  obtain ⟨P,step,mem⟩ := parallel_factor_block edge ⟨b,(mem_boxDomains b).mp da⟩
  let H := Function.update B z P
  have top : boxDomains S.domains (fun v => (H v).elts) = E := by
    ext ⟨v,x⟩; by_cases dx : (v,x) ∈ S.domains
    · let y : DomainAt S.domains v := ⟨x,dx⟩
      rw [Synchronized.mem_anchorBox,mem_boxDomains y,mem_boxDomains y]
      by_cases h : v=z
      · subst v
        simp only [H,Function.update_self,mem,anchorCode_eq,true_implies]
        change (_ ∧ key x = key a) ↔ (_ ∧ key x = q)
        rw [atq rfl]
      · simp [H,h]
    · constructor
      · intro h; exact (dx (Finset.filter_subset _ _ h)).elim
      · intro h; exact (dx (Finset.filter_subset _ _ ((Synchronized.mem_anchorBox z key _ _).mp h).1)).elim
  have strongH (v) : Strong (H v) (B v) := by
    by_cases h : v=z
    · subst v; simpa only [H,Function.update_self] using (Strong.cons ⟨σ,step⟩ (Strong.refl (B z)))
    · simpa only [H,Function.update_of_ne h] using Strong.refl (B v)
  choose U fibres path using fun v => enforce_strong_fibre S.special cl cc.1 H
    (fun i => (strongH i).trans (root i)) v (top.symm ▸ allLive v)
  have fibre (v) : (U v).elts = domainFiber S.domains (enforce N E) v := top ▸ fibres v
  have eqn : boxDomains S.domains (fun v => (U v).elts) = enforce N E := by
    ext ⟨v,x⟩
    constructor
    · intro h
      let y : DomainAt S.domains v := ⟨x,(Finset.filter_subset ..) h⟩
      exact (Set.ext_iff.mp (fibre v) y).mp ((mem_boxDomains y).mp h)
    · intro h
      let y : DomainAt S.domains v := ⟨x,(Finset.filter_subset ..) ((Synchronized.mem_anchorBox z key _ _).mp (spec.1 h)).1⟩
      exact (mem_boxDomains y).mpr ((Set.ext_iff.mp (fibre v) y).mpr h)
  have paths v := (path v).trans (strongH v)
  obtain ⟨_,d,hd,out⟩ := Set.ssubset_iff_exists.mp step.1
  exact ⟨U,eqn,paths,strict_box_mass (fun v => (paths v).subset) hd (fun h => out
    (show d ∈ P.elts by simpa only [H,Function.update_self] using (path z).subset h))⟩

end ZhukCSP.Simplified
