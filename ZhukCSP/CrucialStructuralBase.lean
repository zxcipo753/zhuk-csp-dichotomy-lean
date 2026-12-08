import ZhukCSP.LocalStructureDescent
import ZhukCSP.DividingRowDescent

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- Without a proper local step the parent has neither proper binary
absorbers nor proper centers. The ambient congruence for a local step is full. -/
theorem free_of_no_local_step {X : StrategyCarrier m} (B : Subalg X)
    (none : ∀ U, ¬ (Step (.localStep .ba) U B ∨ Step (.localStep .central) U B)) : BACFree B.alg := by
  classical
  constructor
  · intro P ba live; by_contra small
    obtain ⟨U,st⟩ := local_block_lift B (T := .ba) live small ba.2.2.1 ba
    exact none U (Or.inl st)
  · intro P cen live; by_contra small
    obtain ⟨_,abs⟩ := cen.absorbs
    obtain ⟨U,st⟩ := local_block_lift B (T := .central) live small abs.2.2.1 cen
    exact none U (Or.inr st)

omit [∀ v, Nonempty (DomainAt S.domains v)] in
/-- A crucial one-consistent box with inhabited original rows has a
nontrivial coordinate. This includes nullary constraints and empty scopes. -/
theorem nontrivial_crucial_coordinate (B : ∀ v, Subalg (domainAlg S.special v))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts))) (rows : ∀ r, ∃ t, (net r).Valid S.domains t)
    (bad : ¬ ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts) : ∃ v, Nontrivial (B v).alg := by
  classical
  by_contra! none
  choose x bx using fun v => (B v).live
  apply bad; refine ⟨x,fun r => ?_,bx⟩
  cases isEmpty_or_nonempty (Fin (net r).arity) with
  | inl no =>
    obtain ⟨t,vt⟩ := rows r
    exact (congrArg (· ∈ (net r).rows) (Subsingleton.elim t ((fun v => (x v).val) ∘ (net r).scope))).mp vt.1
  | inr has =>
    obtain ⟨i⟩ := has
    obtain ⟨t,vt,_⟩ := one _ ((mem_boxDomains _).mpr (bx ((net r).scope i))) r i rfl
    let y (j) : DomainAt S.domains ((net r).scope j) := ⟨t j,(Finset.mem_filter.mp (vt.2.1 j)).1⟩
    have eqn : t = (fun v => (x v).val) ∘ (net r).scope := by
      funext j
      exact congrArg (fun a : (B ((net r).scope j)).alg => a.val.val)
        ((none _).elim ⟨y j,(mem_boxDomains (C := fun i => (B i).elts) (y j)).mp (vt.2.1 j)⟩ ⟨_,bx _⟩)
    exact (congrArg (· ∈ (net r).rows) eqn).mp vt.1

end ZhukCSP.Simplified
