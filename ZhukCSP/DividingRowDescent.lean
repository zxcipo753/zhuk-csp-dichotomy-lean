import ZhukCSP.RankedRowRectangles
import ZhukCSP.MinimalParameterClasses

namespace ZhukCSP.Simplified

/-- A dividing congruence seen by a minimal block strictly shrinks the
parent even when the weakening witness lies in a different parallel block. -/
theorem strict_minimal_dividing_class {X : StrategyCarrier m} {B C F : Subalg X} {t σ}
    (edge : StepAt (.factor t) σ F B) (minimal : MinimalMulti t C B) : ∃ a ∈ B.elts, a ∉ C.elts := by
  obtain ⟨b,bc⟩ := C.live
  obtain ⟨u,pu,vu⟩ := parallel_factor_block edge ⟨b,((minimal_multi_iff_class minimal bc b).mp bc).1⟩
  obtain ⟨_,a,ba,na⟩ := Set.ssubset_iff_exists.mp pu.1
  exact ⟨a,ba,fun ca => na ((vu _).mpr ⟨ba,((minimal_multi_iff_class minimal bc a).mp ca).2 σ ⟨F,edge⟩⟩)⟩

variable {V J A : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- The complete dividing-parent rectangularity argument of 41(1a).
The row that loses all tuples is forced to be the chosen row. In the
other case its full cylinder is retained by the smaller crucial weakening. -/
theorem ranked_dividing_rectangles (inj : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (rows : ∀ r, ∃ t, (net r).Valid S.domains t)
    (B : ∀ v, Subalg (domainAlg S.special v)) (base : ∀ v, Strong (B v) (Subalg.full (domainAlg S.special v)))
    (one : OneConsistent net (boxDomains S.domains (fun v => (B v).elts))) (free : ∀ v, SFree (B v).alg)
    {z} {F : Subalg (domainAlg S.special z)} {t σ} (edge : StepAt (.factor t) σ F (B z))
    (crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ (B v).elts})
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    ∀ r L, cornerExtension L ((net r).typedRows S.domains) = (net r).typedRows S.domains := by
  classical
  intro r L
  obtain ⟨x,bx,other,weak⟩ := crucial.2 r
  choose C minimal fits cls using fun v => minimal_class_through t (B v) ⟨x v,bx v⟩
  have sub (v) {a} (h : a ∈ (C v).elts) := ((cls v a).mp h).1
  have st (v) : MultiStep t (C v) (B v) := by
    obtain ⟨U,e,h⟩ := (minimal v).1
    exact (Subalg.ext e : U = C v) ▸ h
  obtain ⟨a,ba,lost⟩ := strict_minimal_dividing_class edge (minimal z)
  have rank := strict_box_mass (fun v _ => sub v) ba lost
  rcases minimal_dividing_consistency S.special cl cc.1 B C base one free minimal with ⟨k,dead⟩ | reduced
  · have eqn : k = r := by
      by_contra ne
      exact dead ⟨x.values ∘ (net k).scope,other k ne,fun i => (mem_boxDomains _).mpr (fits _),fun _ _ e => congrArg x.values e⟩
    subst k
    cases isEmpty_or_nonempty (Fin (net r).arity) with
    | inl no =>
      apply Set.Subset.antisymm _ (cornerExtension_contains ..)
      rintro u ⟨v,_,rv,_⟩
      exact (Subsingleton.elim v u) ▸ rv
    | inr has =>
      obtain ⟨i⟩ := has
      have raw (j) (a : DomainAt S.domains ((net r).scope j)) : ∃ y ∈ (net r).typedRows S.domains, y j = a := by
        obtain ⟨s,vs,atj⟩ := cc.1 _ a.property r j rfl
        exact ⟨fun l => ⟨s l,vs.2.1 l⟩,vs.1,Subtype.ext atj⟩
      obtain ⟨s,vs,_⟩ := one _ ((mem_boxDomains (x ((net r).scope i))).mpr (bx _)) r i rfl
      let p (j) : DomainAt S.domains ((net r).scope j) := ⟨s j,(Finset.mem_filter.mp (vs.2.1 j)).1⟩
      apply crucial_row_all_cuts (Y := fun j => domainAlg S.special ((net r).scope j))
        (R := (net r).typedRows S.domains) (B := fun j => B ((net r).scope j)) (C := fun j => C ((net r).scope j))
        (fun _ => cl r) raw (fun _ => base _) (fun _ => st _) ⟨p,vs.1,fun j => (mem_boxDomains (p j)).mp (vs.2.1 j)⟩ _ _ L
      · rintro ⟨y,ry,cy⟩
        exact dead ⟨fun j => (y j).val,ry,fun j => (mem_boxDomains _).mpr (cy j),
          fun i j e => congrArg (fun l => (y l).val) (inj r e)⟩
      · intro U closed lt
        exact ⟨(net r).view x,((net r).mem_onScope _ ((net r).view x)).mp weak U closed lt,fun j => fits _⟩
  · exact ranked_retained_rectangle inj cl cc irr rows C (fun v => (st v).strong_root (base v)) reduced
      (fun ⟨s,ss,cs⟩ => crucial.1 ⟨s,fun v => sub v (cs v),ss⟩) r ⟨x,fits,other,weak⟩ rank below L

end ZhukCSP.Simplified
