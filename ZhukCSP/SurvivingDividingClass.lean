import ZhukCSP.PrunedClassSpectra
import ZhukCSP.RelativePCReductions
import ZhukCSP.DividingCongruences

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- Ambient code for an anchor class, used only at values in its domain. -/
noncomputable def anchorCode (S : StrategyStage V A m) [∀ v, Nonempty (DomainAt S.domains v)]
    (z : V) (σ : Congruence (singleAlg (S.op z))) (a : A) : Quotient σ.toSetoid := by
  classical exact Quotient.mk σ.toSetoid (if h : (z,a) ∈ S.domains then ⟨a,h⟩ else Classical.choice inferInstance)

omit [Fintype V] [Fintype A] in
theorem anchorCode_eq (z : V) (σ : Congruence (singleAlg (S.op z))) (a b : DomainAt S.domains z) :
    σ.r a b ↔ anchorCode S z σ a.val = anchorCode S z σ b.val := by
  classical
  have val (x : DomainAt S.domains z) : anchorCode S z σ x.val = Quotient.mk σ.toSetoid x := by
    unfold anchorCode; rw [dite_eq_left x.property]
  rw [val,val]; exact ⟨Quotient.sound,Quotient.exact⟩

noncomputable def survivingClass [Finite J] (net : J → Table V A) (S : StrategyStage V A m) [∀ v, Nonempty (DomainAt S.domains v)]
    (B : ∀ v, Subalg (domainAlg S.special v)) (z : V) (σ : Congruence (singleAlg (S.op z))) : Prop := by
  classical
  let _ := Fintype.ofFinite J
  exact ∃ q a, (z,a) ∈ enforce net (Synchronized.anchorBox (boxDomains S.domains (fun v => (B v).elts)) z (anchorCode S z σ) q)

omit [Fintype V] in
/-- A dividing PC parent always has a surviving class. One literal tree
can witness the pruning of the chosen class, and Lemma 37 realizes its root. -/
theorem pc_class_survives [Finite J] (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (B : ∀ v, Subalg (domainAlg S.special v)) (root : ∀ v, Strong (B v) (Subalg.full _))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts))) (z : V)
    {σ : Congruence (singleAlg (S.op z))} {C : Subalg (domainAlg S.special z)} (step : StepAt (.factor .pc) σ C (B z)) :
    survivingClass net S B z σ := by
  classical
  let _ := Fintype.ofFinite J
  let key := anchorCode S z σ
  obtain ⟨c,hc⟩ := C.live
  let q := key c.val
  obtain ⟨G,ker,_,_,_,d,cls⟩ := step.2
  have code (a : DomainAt S.domains z) (ha : a ∈ C.elts) : key a.val=q := (anchorCode_eq z σ a c).mp
    ((ker _ _).mpr (((Set.ext_iff.mp cls _).mp ha).2.trans (((Set.ext_iff.mp cls _).mp hc).2.symm)))
  let D := boxDomains S.domains (fun v => (B v).elts)
  let E := Synchronized.anchorBox D z key q
  obtain ⟨t,test⟩ := enforce_tree_domains net E z
  obtain ⟨x,hx⟩ := relative_pc_tree_pins S.special cl cc B root one ⟨σ,step⟩ t
  let U := Function.update B z C
  let a := SupportTree.coord t.root t.label_root x
  have hold : t.Holds (boxDomains S.domains (fun v => (U v).elts)) a.val :=
    (Set.ext_iff.mp (t.box_root_image _) a).mpr ⟨x,hx,rfl⟩
  have le : boxDomains S.domains (fun v => (U v).elts) ⊆ E := by
    rintro ⟨v,b⟩ h
    let y : DomainAt S.domains v := ⟨b,(Finset.mem_filter.mp h).1⟩
    have uy := (mem_boxDomains y).mp h
    apply (Synchronized.mem_anchorBox z key _ _).mpr
    by_cases e : v=z
    · subst v; have cy : y ∈ C.elts := by simpa only [U,Function.update_self] using uy
      exact ⟨(mem_boxDomains y).mpr (step.1.subset cy),fun _ => code y cy⟩
    · exact ⟨(mem_boxDomains y).mpr (by simpa only [U,Function.update_of_ne e] using uy),fun eqn => (e eqn).elim⟩
  obtain ⟨s,real,eqn⟩ := (t.holds_iff_realizes _).mp hold
  exact ⟨q,a.val,(test _).mpr ((t.holds_iff_realizes _).mpr ⟨s,t.realizes_mono le real,eqn⟩)⟩

end ZhukCSP.Simplified
