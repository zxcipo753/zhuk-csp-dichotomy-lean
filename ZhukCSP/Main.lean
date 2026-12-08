import ZhukCSP.Reductions
import ZhukCSP.TaylorAbsorption
import ZhukCSP.Consistency
import ZhukCSP.BooleanGadgets
import ZhukCSP.ConsistencyExamples
import ZhukCSP.SemilatticeReduction
import ZhukCSP.SpecialWNU
import ZhukCSP.CenterEssential
import ZhukCSP.BooleanKey
import ZhukCSP.CycleReduction
import ZhukCSP.PCRestriction
import ZhukCSP.AffineCSP

import ZhukCSP.FourTypes
import ZhukCSP.CrucialConstraints
import ZhukCSP.DomainRank
import ZhukCSP.WalkAlgebra
import ZhukCSP.BridgeExamples
import ZhukCSP.BinaryPropagation
import ZhukCSP.CoverFriendship
import ZhukCSP.SupportTrees
import ZhukCSP.ThreeCopy
import ZhukCSP.CentralBox
import ZhukCSP.ParameterFibres
import ZhukCSP.AlgorithmEntry
import ZhukCSP.AlgorithmExamples

namespace ZhukCSP

/-- Core preprocessing and the constant expansion, with both satisfiability equivalences. -/
theorem core_normalization [Fintype A] (T : Template S A) :
    ∃ D : Finset A, IsCore (induced T D) ∧
      (∀ {V : Type} [Fintype V] (I : Instance S V), Solvable T I ↔ Solvable (induced T D) I) ∧
      ∀ {V : Type} [Fintype V] (I : Instance (pinSig S D) V),
        Solvable (withPins (induced T D)) I ↔ Solvable (induced T D) (removePins (induced T D) I) := by
  obtain ⟨D,hc,_,hr,_⟩ := exists_core_retract T
  exact ⟨D,hc,fun I => retract_solvable hr I,fun I => (removePins_correct hc I).symm⟩

end ZhukCSP
