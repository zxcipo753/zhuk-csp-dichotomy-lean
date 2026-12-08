import ZhukCSP.LocalCrucialSafety
import ZhukCSP.EssentialCrucialRows
import ZhukCSP.RelativeCrucialRectangles
import ZhukCSP.CoverIrreducibility

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- The mass-induction hypothesis for the structural part of 41. Quantification
is over finite normalized constraint families on the original variable set. -/
def CrucialStructureBelow (S : StrategyStage V A m) [∀ v, Nonempty (DomainAt S.domains v)] (bound : Nat) : Prop :=
  ∀ {K : Type} [Finite K] (N : K → Table V A) (C : ∀ v, Subalg (domainAlg S.special v)),
    reductionMass (boxDomains S.domains (fun v => (C v).elts)) < bound →
    (∀ r, Function.Injective (N r).scope) → (∀ r i, (N r).essentialColumn S.domains i) →
    (∀ r, (N r).CompatibleOn S.domains S.op) → CycleConsistent N S.domains → Irreducible N S.domains →
    (∀ v, Strong (C v) (Subalg.full (domainAlg S.special v))) →
    OneConsistent N (boxDomains S.domains (fun v => (C v).elts)) →
    CrucialRows N S.domains S.op {x | ∀ v, x v ∈ (C v).elts} →
    (∀ r L, cornerExtension L ((N r).typedRows S.domains) = (N r).typedRows S.domains) ∧
      CrucialCoverAlternative N S (fun v => (C v).elts)

omit [∀ v, Nonempty (DomainAt S.domains v)] in
theorem strict_box_mass {B U : ∀ v, Subalg (domainAlg S.special v)} (sub : ∀ v, (U v).elts ⊆ (B v).elts)
    {v} {a : DomainAt S.domains v} (old : a ∈ (B v).elts) (lost : a ∉ (U v).elts) :
    reductionMass (boxDomains S.domains (fun v => (U v).elts)) <
      reductionMass (boxDomains S.domains (fun v => (B v).elts)) := by
  classical
  apply proper_reduction_mass_lt
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,fun eqn => lost ((mem_boxDomains a).mp (eqn.symm ▸ (mem_boxDomains a).mpr old))⟩
  rintro ⟨v,b⟩ hb
  let x : DomainAt S.domains v := ⟨b,(Finset.mem_filter.mp hb).1⟩
  exact (mem_boxDomains x).mpr (sub v ((mem_boxDomains x).mp hb))

omit [Fintype V] [Fintype A] in
theorem cover_one_on_same_variables {K : Type} {N : J → Table V A} {M : K → Table V A} {D E : Domains V A}
    (F : ExpandedCover N D M D) (same : F.parent = id) (sub : E ⊆ D) (one : OneConsistent N E) :
    OneConsistent M E := by
  have eqn : F.restrictedDomains E = E := by
    ext ⟨v,a⟩; simpa only [same,id_eq] using F.mem_restrictedDomains sub v a
  exact eqn ▸ (F.onRestriction sub).oneConsistent one

end ZhukCSP.Simplified
