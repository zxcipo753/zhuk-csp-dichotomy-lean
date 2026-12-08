import ZhukCSP.CoveredLocalPins
import ZhukCSP.Corollary40
import ZhukCSP.ScopedCrucialSelection
import ZhukCSP.WeakeningMeasure

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- Both alternatives of 41(1) contradict cruciality at an absorbing
restriction of a feasible strong box. The argument permits a different BA
or central restriction in every coordinate. -/
theorem local_crucial_alternative_impossible (cc : CycleConsistent net S.domains)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (B U : ∀ v, Subalg (domainAlg S.special v))
    (root : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (steps : ∀ v, U v = B v ∨ Step (.localStep .ba) (U v) (B v) ∨ Step (.localStep .central) (U v) (B v))
    (old : ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts)
    (crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (U v).elts})
    (alternative : CrucialCoverAlternative net S (fun v => (U v).elts)) : False := by
  have sub (v) : (U v).elts ⊆ (B v).elts := by
    rcases steps v with e | ⟨_,edge⟩ | ⟨_,edge⟩
    · exact e ▸ Set.Subset.rfl
    · exact edge.1.subset
    · exact edge.1.subset
  cases alternative with
  | connected H conn sd linear =>
    obtain ⟨x,sx,bx⟩ := old
    choose a ha using fun v => (U v).live
    obtain ⟨r,⟨i⟩⟩ := exists_crucial_incidence (S := S) crucial ⟨a,ha⟩ ⟨x,sx⟩
    have lin := linear r i
    rw [incidence_canonical H (one_of_solution_subdirect sd) cl r i] at lin
    exact zhuk_40 S.special cl sd r i (H.rect r i) B U root
      (fun v => (steps v).imp_right (fun e => e.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)))
      ⟨x,sx,bx⟩ (fun ⟨a,sa,ua⟩ => crucial.1 ⟨a,ua,sa⟩) lin (crucial.2 r)
  | covered F Ω _ H conn lk miss bad =>
    apply covered_absorbing_pin_contradiction F Ω H cc conn lk miss B U sub _ old bad
    intro v
    rcases steps v with e | ⟨_,edge⟩ | ⟨_,edge⟩
    · have all : (Subtype.val ⁻¹' (U v).elts : Set (B v).alg) = Set.univ :=
        Set.eq_univ_iff_forall.mpr (fun a => e.symm ▸ a.property)
      rw [all]; exact (central_universe _).absorbs
    · exact ⟨2,edge.2.2⟩
    · exact edge.2.2.absorbs

end ZhukCSP.Simplified
