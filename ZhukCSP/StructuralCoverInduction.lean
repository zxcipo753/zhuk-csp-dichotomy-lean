import ZhukCSP.NullaryCrucialStructure
import ZhukCSP.SurvivingClassAlternative

namespace ZhukCSP.Simplified

variable {V A : Type} [Fintype V] [Fintype A]

/-- The remaining structural construction in Case 2 of Theorem 41. Its
input includes the established all-cut law and a proper dividing pin with
a surviving class. Only smaller-mass weakenings may invoke the structural hypothesis. -/
def FreeParentCoverStep (S : StrategyStage V A m) [∀ v, Nonempty (DomainAt S.domains v)] : Prop :=
  ∀ {J : Type} [Finite J] (net : J → Table V A) (B : ∀ v, Subalg (domainAlg S.special v)),
    (∀ r, Function.Injective (net r).scope) → (∀ r i, (net r).essentialColumn S.domains i) →
    (∀ r, (net r).CompatibleOn S.domains S.op) → CycleConsistent net S.domains → Irreducible net S.domains →
    (∀ v, Strong (B v) (Subalg.full (domainAlg S.special v))) → (∀ v, BACFree (B v).alg) →
    OneConsistent net (boxDomains S.domains (fun v => (B v).elts)) →
    CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts} →
    (∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains) →
    ∀ z (F : Subalg (domainAlg S.special z)) t σ, (t = .linear ∨ t = .pc) → StepAt (.factor t) σ F (B z) →
    survivingClass net S B z σ →
    CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts))) →
    CrucialCoverAlternative net S (fun v => (B v).elts)

variable {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)]

/-- The whole mass induction is carried out under the one free-parent
cover construction. The safety and all-cut conclusions, normalization and
degenerate cases are all discharged by the induction. -/
theorem structure_below_of_free_parent (build : FreeParentCoverStep S) : ∀ d, CrucialStructureBelow S d := by
  classical
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro J fin N B lt inj ess cl cc irr root one crucial
    let _ := Fintype.ofFinite J
    have below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts))) := ih _ lt
    by_cases inhabited : ∀ r, ∃ t, (N r).Valid S.domains t
    · by_cases localPin : ∃ (v : V) (C : Subalg (domainAlg S.special v)), Step (.localStep .ba) C (B v) ∨ Step (.localStep .central) C (B v)
      · obtain ⟨v,C,ba | central⟩ := localPin
        · exact ranked_local_structure inj ess cl cc irr inhabited B root one (Or.inl rfl) ba crucial below
        · exact ranked_local_structure inj ess cl cc irr inhabited B root one (Or.inr rfl) central crucial below
      · have free v := free_of_no_local_step (B v) (fun U edge => localPin ⟨v,U,edge⟩)
        have close {v F t σ} (kind : t = .linear ∨ t = .pc) (edge : StepAt (.factor t) σ F (B v))
            (rect : ∀ r L, cornerExtension L ((N r).typedRows S.domains) = (N r).typedRows S.domains) :=
          (structure_or_surviving_class inj ess cl cc irr B root one crucial rect v edge kind).elim id
            (fun live => build N B inj ess cl cc irr root free one crucial rect v F t σ kind edge live below)
        obtain ⟨v,non⟩ := nontrivial_crucial_coordinate B one inhabited (fun ⟨x,sx,bx⟩ => crucial.1 ⟨x,bx,sx⟩)
        let _ : Nontrivial (B v).alg := non
        obtain ⟨F,ba | cen | lin | pc⟩ := next_at_strong_parent (root v)
        · exact (localPin ⟨v,F,Or.inl ba⟩).elim
        · exact (localPin ⟨v,F,Or.inr cen⟩).elim
        · obtain ⟨σ,e⟩ := lin
          have rect := ranked_dividing_rectangles inj cl cc irr inhabited B root one (fun v => (free v).sFree) e crucial below
          exact ⟨rect,close (Or.inl rfl) e rect⟩
        · obtain ⟨σ,e⟩ := pc
          have rect := ranked_dividing_rectangles inj cl cc irr inhabited B root one (fun v => (free v).sFree) e crucial below
          exact ⟨rect,close (Or.inr rfl) e rect⟩
    · obtain ⟨_,empty⟩ := Classical.not_forall.mp inhabited
      exact nullary_crucial_structure cl cc crucial empty

end ZhukCSP.Simplified
