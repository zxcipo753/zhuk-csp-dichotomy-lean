import ZhukCSP.MaximalPCStarLift
import ZhukCSP.RelativePCReductions
import ZhukCSP.MinimalDividingClasses

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

def CompatibleCover.follow (L : CompatibleCover net S) (N : CompatibleCover L.child L.map.stage) :
    CompatibleCover net S where
  Vars := N.Vars
  Rows := N.Rows
  finiteVars := N.finiteVars
  finiteRows := N.finiteRows
  child := N.child
  domains := N.domains
  map := L.map.comp N.map
  closed := N.closed

theorem full_box_domains {U B : Type} (stage : StrategyStage U B m) [Fintype B] [∀ u, Nonempty (DomainAt stage.domains u)] :
    boxDomains stage.domains (fun v => (Subalg.full (domainAlg stage.special v)).elts) = stage.domains := by
  classical
  ext ⟨v,a⟩
  exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => (mem_boxDomains (⟨a,h⟩ : DomainAt stage.domains v)).mpr trivial⟩

/-- Pin every child of the distinguished variable. This is a single PC
step at each such child and the full algebra everywhere else. -/
theorem cover_pc_class_box (L : CompatibleCover net S) [∀ v, Nonempty (DomainAt S.domains v)]
    [∀ v, Nonempty (DomainAt L.map.stage.domains v)] (u : V) {C : Subalg (domainAlg S.special u)}
    (edge : Step (.factor .pc) C (Subalg.full (domainAlg S.special u)))
    (key : A → Q) (d : Q) (pin : ∀ a : DomainAt S.domains u, a ∈ C.elts ↔ key a.val = d) :
    ∃ U : ∀ v, Subalg (domainAlg L.map.stage.special v),
      (∀ v, U v = Subalg.full _ ∨ Step (.factor .pc) (U v) (Subalg.full _)) ∧
      ∀ v a, a ∈ (U v).elts ↔ (L.map.parent v = u → key a.val = d) := by
  classical
  let B := Function.update (fun v => Subalg.full (domainAlg S.special v)) u C
  have test v (a : DomainAt S.domains v) : a ∈ (B v).elts ↔ (v = u → key a.val = d) := by
    by_cases e : v=u
    · subst v; simpa [B] using pin a
    · simp [B,e,Subalg.full]
  have st v : B v = Subalg.full _ ∨ Step (.factor .pc) (B v) (Subalg.full _) := by
    by_cases e : v=u
    · subst v; exact Or.inr (by simpa only [B,Function.update_self] using edge)
    · exact Or.inl (Function.update_of_ne e ..)
  let hom (v) : (domainAlg L.map.stage.special v).Hom (domainAlg S.special (L.map.parent v)) (L.map.domainEquiv v) := fun _ _ => rfl
  let U (v) := (B (L.map.parent v)).preimage (hom v) (L.map.domainEquiv v).surjective
  refine ⟨U,fun v => ?_,fun v a => test _ (L.map.domainEquiv v a)⟩
  have full : (Subalg.full (domainAlg S.special (L.map.parent v))).preimage (hom v) (L.map.domainEquiv v).surjective = Subalg.full _ :=
    Subalg.ext rfl
  rcases st (L.map.parent v) with eqn | ⟨σ,step⟩
  · exact Or.inl ((congrArg (fun B => B.preimage (hom v) (L.map.domainEquiv v).surjective) eqn).trans full)
  · exact Or.inr ⟨σ.pull (hom v),full ▸ stepAt_pull (hom v) (L.map.domainEquiv v).surjective step⟩

/-- Any class of the chosen dividing PC quotient defines a proper root step. -/
theorem parallel_pc_fibre {X : StrategyCarrier m} [Nonempty X] {C : Subalg X} {σ} (s : StepAt (.factor .pc) σ C (Subalg.full X))
    (F : Factor X) (ker : ∀ a b, σ.r a b ↔ F.map a = F.map b) (d : F.target) :
    ∃ B : Subalg X, Step (.factor .pc) B (Subalg.full X) ∧ ∀ a, a ∈ B.elts ↔ F.map a = d := by
  obtain ⟨x,rfl⟩ := F.onto d
  obtain ⟨B,step,cls⟩ := parallel_factor_block s ⟨x,trivial⟩
  exact ⟨B,⟨σ,step⟩,fun a => (cls a).trans ⟨fun h => (ker _ _).mp h.2,fun eqn => ⟨trivial,(ker _ _).mpr eqn⟩⟩⟩

end ZhukCSP.Simplified
