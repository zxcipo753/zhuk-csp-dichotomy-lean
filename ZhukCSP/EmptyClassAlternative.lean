import ZhukCSP.RetainedDividingRoutes
import ZhukCSP.DividingAnchorAlternative
import ZhukCSP.NullaryCrucialStructure

namespace ZhukCSP.Simplified

variable {V J A Q : Type} [Fintype V] [Fintype J] [Fintype A] [Fintype Q]
    {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)] {net : J → Table V A}

/-- Structural Case 2 of 41 when no class of the dividing linear
congruence survives one-consistency. The paths realizing the bridges are
extracted from a single tree in the unrestricted network. -/
theorem alternative_of_no_linear_class [DecidableEq V] [DecidableEq A]
    (inj : ∀ r, Function.Injective (net r).scope) (ess : ∀ r i, (net r).essentialColumn S.domains i)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (B : ∀ v, Subalg (domainAlg S.special v))
    (root : ∀ v, Strong (B v) (Subalg.full _)) (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts)))
    (bad : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts})
    (cuts : ∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains)
    (z : V) {σ : Congruence (singleAlg (S.op z))} {C : Subalg (domainAlg S.special z)}
    (pin : StepAt (.factor .linear) σ C (B z)) (key : A → Q)
    (code : ∀ a b : DomainAt S.domains z, σ.r a b ↔ key a.val=key b.val)
    (dead : ∀ q a, (z,a) ∉ enforce net (Synchronized.anchorBox (boxDomains S.domains (fun v => (B v).elts)) z key q)) :
    CrucialCoverAlternative net S (fun v => (B v).elts) := by
  classical
  by_cases live : ∀ r, ∃ t, (net r).Valid S.domains t
  · let D := boxDomains S.domains (fun v => (B v).elts)
    have bmem v := (B v).live
    have inh v : ∃ a, (v,a) ∈ D := by obtain ⟨a,h⟩ := bmem v; exact ⟨a.val,(mem_boxDomains a).mpr h⟩
    obtain ⟨F,norm,cr,sd,⟨s,sol,bs⟩,paths⟩ := no_surviving_class_tree cl cc.1 D (Finset.filter_subset ..) one inh z key dead
    let y : DomainAssignment F.domains := fun v => ⟨s v,sol.1 v⟩
    obtain ⟨H,coords⟩ := canonical_crucial_incidences cl cc.1 inj ess bad (fun r i => cuts r {i})
    have each (r : J) (j : Fin (net r).arity) :
        LinearEquality (factorOfCongruence (domainAlg S.special ((net r).scope j)) (H.con r ((net r).scope j))).target ∧
          BridgeRoute net (D := S.domains) (M := fun v => singleAlg (S.op v)) σ (H.con r ((net r).scope j)) := by
      obtain ⟨k,o,e,cols,eqn,col⟩ := retained_common_class_row F _ D (fun _ a => (mem_boxDomains a).mpr) z key inj norm bad cr.1 r
      subst r
      obtain ⟨i,rfl⟩ := col j (ess o.index j)
      have ty := retained_incidence_type F o cols eqn H i sd
      obtain ⟨lin,v,name,G,diag⟩ := F.relative_class_incidence B root z pin key code k i sd
        (o.copy_rectangle cols eqn i (H.rect o.index (o.columns i)))
        ⟨y,sol.2,fun v => (mem_boxDomains (F.map.domainEquiv v (y v))).mp (bs v)⟩ cr (ty.1.mp (coords _ _))
      exact ⟨ty.2.mp lin.2,retained_cover_route F o cols eqn H i sd name (paths _ _) G diag⟩
    apply alternative_of_dividing_routes cl cc irr inj live bad H (dividing_tag_star pin).1 (fun r i => (each r i).1)
    rintro r _ ⟨i,rfl⟩; exact (each r i).2
  · obtain ⟨r,empty⟩ := Classical.not_forall.mp live
    exact (nullary_crucial_structure cl cc bad empty).2

end ZhukCSP.Simplified
