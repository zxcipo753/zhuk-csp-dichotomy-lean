import ZhukCSP.SolutionScope
import ZhukCSP.SubdirectBinaryStrategy

namespace ZhukCSP

inductive MinimalStrongStep [Finite A] {D : Domains V A} (w : ∀ v, Op (DomainAt D v) m)
    (F : Domains V A) : Prop
  | binary (t : Term (oneOpSig m) (Fin 2))
      (minimal : ∀ v, Minimal (fun U => BinaryBlock (singleAlg (w v)) t U Set.univ) (domainFiber D F v))
  | central (minimal : ∀ v, Minimal (fun U => U.Nonempty ∧ IsCentral (w v) U) (domainFiber D F v))

theorem MinimalStrongStep.strong [Finite A] {D F : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (step : MinimalStrongStep w F) : StrongStep w (domainFiber D F) := by
  cases step with
  | binary t h => exact .binary t (fun v => (h v).1)
  | central h => exact .central (fun v => (h v).1.2)

theorem strict_of_proper_pin {D F : Domains V A} {u} {B : Set (DomainAt D u)}
    (le : F ⊆ D) (proper : B ≠ Set.univ) (pin : domainFiber D F u ⊆ B) : F ⊂ D := by
  apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨le,fun e => proper ?_⟩
  subst F; exact Set.eq_univ_iff_forall.mpr (fun a => pin a.property)

def PCStage [Finite A] {D : Domains V A} (w : ∀ v, Op (DomainAt D v) m) :=
  (∀ v, BinaryFree (singleAlg (w v))) ∧ ∀ v, CenterFree (w v)

/-- Whenever a strong subalgebra remains, one strict minimal reduction
preserves subdirect solutions. Its proper pin witnesses strict descent. -/
theorem choose_minimal_strong [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (sd : SolutionsSubdirect net D) (inh : ∀ v, ∃ a, (v,a) ∈ D) (need : ¬ PCStage w) :
    ∃ F ⊂ D, MinimalStrongStep w F ∧ SolutionsSubdirect net F ∧ ∀ v, ∃ a, (v,a) ∈ F := by
  classical
  by_cases bfree : ∀ v, BinaryFree (singleAlg (w v))
  · have no : ¬ ∀ v, CenterFree (w v) := fun h => need ⟨bfree,h⟩
    unfold CenterFree at no; push Not at no
    obtain ⟨u,B,hc,ne,pr⟩ := no
    obtain ⟨F,le,dir,live,sub,minimal⟩ := subdirect_minimal_center cl hw sd inh ne hc
    exact ⟨F,strict_of_proper_pin le pr sub,.central minimal,dir,live⟩
  · unfold BinaryFree at bfree; push Not at bfree
    obtain ⟨u,B,hb,ne,pr⟩ := bfree
    obtain ⟨t,F,le,dir,live,sub,minimal⟩ := subdirect_minimal_binary cl sd inh ne hb
    exact ⟨F,strict_of_proper_pin le pr sub,.binary t minimal,dir,live⟩

/-- A finite strategy with strict, one-consistent, fiberwise minimal
nonlinear steps. The final PC step is permitted only on eligible domains. -/
inductive MinimalNonlinearStrategyTo [Finite A] (net : J → Table V A) (target : Domains V A) :
    (D : Domains V A) → (∀ v, Op (DomainAt D v) m) → Prop
  | done {D w} (inside : D ⊆ target) : MinimalNonlinearStrategyTo net target D w
  | strong {D F w} (lt : F ⊂ D) (step : MinimalStrongStep w F) (one : OneConsistent net F)
      (inh : ∀ v, ∃ a, (v,a) ∈ F)
      (tail : MinimalNonlinearStrategyTo net target F
        (inducedOp lt.subset fun v => (step.strong.at_domain v).closed)) : MinimalNonlinearStrategyTo net target D w
  | pc {D F w} (lt : F ⊂ D) (eligible : PCStage w)
      (red : StrategyReduction net D (fun v => PCSubuniverse (w v)) F)
      (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D F v))
      (inside : F ⊆ target) : MinimalNonlinearStrategyTo net target D w

theorem MinimalNonlinearStrategyTo.mono [Finite A] {net : J → Table V A} {D T E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (h : MinimalNonlinearStrategyTo net T D w) (le : T ⊆ E) :
    MinimalNonlinearStrategyTo net E D w := by
  induction h with
  | done sub => exact .done (sub.trans le)
  | strong lt step oc inh _ ih => exact .strong lt step oc inh ih
  | pc lt pc red minimal sub => exact .pc lt pc red minimal (sub.trans le)

end ZhukCSP
