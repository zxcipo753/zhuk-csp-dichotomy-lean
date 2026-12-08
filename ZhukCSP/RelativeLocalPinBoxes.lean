import ZhukCSP.RankedLocalSafety
import ZhukCSP.RelativeLocalExtensions

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype J] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- Convert the one-consistent domains produced by 37 into actual strong
steps in the original coordinate algebras. The specified pin is respected. -/
theorem relative_local_pin_box (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (B : ∀ v, Subalg (domainAlg S.special v)) (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts)))
    {z} {F : Subalg (domainAlg S.special z)} {t : LocalType} (kind : t = .ba ∨ t = .central)
    (pin : Step (.localStep t) F (B z)) :
    ∃ U : ∀ v, Subalg (domainAlg S.special v), (U z).elts ⊆ F.elts ∧
      (∀ v, U v = B v ∨ Step (.localStep t) (U v) (B v)) ∧
      OneConsistent net (boxDomains S.domains (fun v => (U v).elts)) := by
  classical
  obtain ⟨E,le,red,live,blocks,inside⟩ := relative_local_pin_extension S.special cl cc B base one kind pin
  have sub (v) (a : DomainAt S.domains v) (h : (v,a.val) ∈ E) : a ∈ (B v).elts := (mem_boxDomains a).mp (le h)
  have c (v) : IsSubuniverse (algebra (B v).alg) {a : (B v).alg | (v,a.val.val) ∈ E} := by
    rcases kind with rfl | rfl
    · exact (blocks v).2.2.1
    · obtain ⟨_,abs⟩ := (blocks v).absorbs
      exact abs.2.2.1
  let U (v) : Subalg (domainAlg S.special v) := {
    elts := domainFiber S.domains E v
    live := by obtain ⟨a,ha⟩ := live v; exact ⟨⟨a,(Finset.mem_filter.mp (le ha)).1⟩,ha⟩
    closed := fun s a h => c v s (fun j => ⟨a j,sub v (a j) (h j)⟩) h }
  have eqn : boxDomains S.domains (fun v => (U v).elts) = E := by
    ext ⟨v,a⟩
    exact ⟨fun h => (mem_boxDomains (⟨a,(Finset.mem_filter.mp h).1⟩ : DomainAt S.domains v)).mp h,
      fun e => (mem_boxDomains (⟨a,(Finset.mem_filter.mp (le e)).1⟩ : DomainAt S.domains v)).mpr e⟩
  refine ⟨U,inside,fun v => ?_,eqn.symm ▸ red⟩
  by_cases e : U v = B v
  · exact Or.inl e
  exact Or.inr ⟨universalCongruence _,lt_of_le_of_ne (sub v) (fun h => e (Subalg.ext h)),
    fun _ _ => trivial,blocks v⟩

/-- BA and central pin safety at an arbitrary strong parent now require only
the structural induction hypothesis at smaller mass. This is the deduction
of the local cases of 43 from 41 applied after the extension in 37. -/
theorem ranked_local_pin [Fintype V] (distinct : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (B : ∀ v, Subalg (domainAlg S.special v))
    (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts)))
    {z} {F : Subalg (domainAlg S.special z)} {t : LocalType} (kind : t = .ba ∨ t = .central)
    (pin : Step (.localStep t) F (B z)) (old : ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts)
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    ∃ x ∈ tableSolutions net S.domains, (∀ v, x v ∈ (B v).elts) ∧ x z ∈ F.elts := by
  obtain ⟨U,inside,steps,red⟩ := relative_local_pin_box cl cc B base one kind pin
  have mix v := (steps v).imp_right (fun h => kind.elim (fun e => Or.inl (e ▸ h)) (fun e => Or.inr (e ▸ h)))
  obtain ⟨x,sx,ux⟩ := ranked_local_safety distinct cl cc irr B U base mix red old below
  exact ⟨x,sx,fun v => (steps v).elim (fun e => e ▸ ux v) (fun ⟨_,s⟩ => s.1.subset (ux v)),inside (ux z)⟩

end ZhukCSP.Simplified
