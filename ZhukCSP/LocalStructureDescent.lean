import ZhukCSP.LocalWeakeningDescent

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

theorem lift_absorbing_alternative (cc : CycleConsistent net S.domains) (B U : ∀ v, Subalg (domainAlg S.special v))
    (sub : ∀ v, (U v).elts ⊆ (B v).elts) (abs : ∀ v, Absorbing (algebra (B v).alg) (Subtype.val ⁻¹' (U v).elts) Set.univ)
    (alt : CrucialCoverAlternative net S (fun v => (U v).elts)) : CrucialCoverAlternative net S (fun v => (B v).elts) := by
  cases alt with
  | connected H conn sd linear => exact .connected H conn sd linear
  | covered F Ω norm H conn lk miss bad =>
    refine .covered F Ω norm H conn lk miss ⟨?_,fun r => ?_⟩
    · rintro ⟨x,bx,sx⟩
      exact cover_forbids_parent_solution F Ω H cc conn lk miss B U sub abs ⟨x,sx,bx⟩ bad
    · obtain ⟨x,ux,other,weak⟩ := bad.2 r
      exact ⟨x,fun v => sub _ (ux v),other,weak⟩

variable [Fintype V] [Fintype J] [∀ v, Nonempty (DomainAt S.domains v)]

/-- The complete local-parent structural step of 41. The returned
cover is crucial in the original parent box. Its variable count does
not enter the mass induction. -/
theorem ranked_local_structure (inj : ∀ r, Function.Injective (net r).scope)
    (ess : ∀ r i, (net r).essentialColumn S.domains i)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (rows : ∀ r, ∃ t, (net r).Valid S.domains t)
    (B : ∀ v, Subalg (domainAlg S.special v)) (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts)))
    {z} {F : Subalg (domainAlg S.special z)} {t : LocalType} (kind : t = .ba ∨ t = .central)
    (pin : Step (.localStep t) F (B z)) (crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts})
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    (∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains) ∧
      CrucialCoverAlternative net S (fun v => (B v).elts) := by
  obtain ⟨U,inside,steps,red⟩ := relative_local_pin_box cl cc B base one kind pin
  have mix v := (steps v).imp_right (fun h => kind.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h)))
  have sub (v) : (U v).elts ⊆ (B v).elts :=
    (steps v).elim (fun e => e ▸ Set.Subset.rfl) (fun ⟨_,s⟩ => s.1.subset)
  have root (v) : Strong (U v) (Subalg.full (domainAlg S.special v)) :=
    (steps v).elim (fun e => e ▸ base v) (fun h => .cons h (base v))
  obtain ⟨_,a,ba,fa⟩ := Set.ssubset_iff_exists.mp pin.choose_spec.1
  have rank := strict_box_mass sub ba (fun ua => fa (inside ua))
  have next := local_descent_crucial inj cl cc irr rows B U base mix red crucial below
  obtain ⟨rect,alt⟩ := below net U rank inj ess cl cc irr root red next
  refine ⟨rect,lift_absorbing_alternative cc B U sub (fun v => ?_) alt⟩
  rcases steps v with eqn | ⟨_,s⟩
  · have e : (Subtype.val ⁻¹' (U v).elts : Set (B v).alg) = Set.univ :=
      Set.eq_univ_iff_forall.mpr (fun x => eqn.symm ▸ x.property)
    rw [e]; exact (central_universe _).absorbs
  · rcases kind with rfl | rfl
    · exact ⟨2,s.2.2⟩
    · exact s.2.2.absorbs

end ZhukCSP.Simplified
