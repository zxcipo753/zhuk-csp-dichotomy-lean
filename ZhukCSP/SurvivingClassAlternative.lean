import ZhukCSP.EmptyClassAlternative
import ZhukCSP.SurvivingDividingClass

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Finite J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {net : J → Table V A}

/-- In a free parent only the nonempty surviving-class family remains.
The empty-class case is discharged without any induction hypothesis. -/
theorem structure_or_surviving_class
    (inj : ∀ r, Function.Injective (net r).scope) (ess : ∀ r i, (net r).essentialColumn S.domains i)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (B : ∀ v, Subalg (domainAlg S.special v))
    (root : ∀ v, Strong (B v) (Subalg.full _)) (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts)))
    (bad : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts})
    (cuts : ∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains)
    (z : V) {σ : Congruence (singleAlg (S.op z))} {C : Subalg (domainAlg S.special z)} {t : DividingType}
    (pin : StepAt (.factor t) σ C (B z)) (kind : t=.linear ∨ t=.pc) :
    CrucialCoverAlternative net S (fun v => (B v).elts) ∨ survivingClass net S B z σ := by
  classical
  rcases kind with rfl | rfl
  · by_cases live : survivingClass net S B z σ
    · exact Or.inr live
    · let _ := Fintype.ofFinite J
      let _ : Fintype (Quotient σ.toSetoid) := Fintype.ofFinite _
      exact Or.inl (alternative_of_no_linear_class inj ess cl cc irr B root one bad cuts z pin (anchorCode S z σ)
        (anchorCode_eq z σ) (fun q a h => live ⟨q,a,h⟩))
  · exact Or.inr (pc_class_survives cl cc B root one z pin)

end ZhukCSP.Simplified
