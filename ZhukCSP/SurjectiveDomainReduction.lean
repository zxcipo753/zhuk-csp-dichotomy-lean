import ZhukCSP.SurjectiveDomainTables

namespace ZhukCSP.StrategyStage.DomainSurjections

variable {A V J : Type} [Fintype A] {S T : StrategyStage V A m} (F : DomainSurjections S T)
    {U : J → Table V A} {E : Domains V A}

noncomputable def box (E : Domains V A) : Domains V A :=
  boxDomains S.domains (fun v => F.map v ⁻¹' domainFiber T.domains E v)

omit [Fintype A] in
theorem mem_box (v) (a : DomainAt S.domains v) : (v,a.val) ∈ F.box E ↔ (v,(F.map v a).val) ∈ E :=
  mem_boxDomains a

/-- Repeated positions use the same section of the homomorphism, chosen
to take the prescribed value at the distinguished occurrence. -/
theorem oneConsistent {le : E ⊆ T.domains} (one : OneConsistent U E) :
    OneConsistent (fun j => F.table (U j)) (F.box E) := by
  classical
  rintro ⟨v,a⟩ ha j i eqn
  change (U j).scope i = v at eqn
  subst v
  let v := (U j).scope i
  let b : DomainAt S.domains v := ⟨a,(Finset.mem_filter.mp ha).1⟩
  obtain ⟨g,right,pin⟩ := F.section_through v b
  obtain ⟨t,ht,e⟩ := one _ ((F.mem_box _ b).mp ha) j i rfl
  let z (k : Fin (U j).arity) : DomainAt T.domains ((U j).scope k) := ⟨t k,le (ht.2.1 k)⟩
  let x (k : Fin (U j).arity) := g ((U j).scope k) (z k)
  have value (k) : F.map _ (x k) = z k := right _ _
  refine ⟨fun k => (x k).val,⟨(F.mem_table _ x).mpr ?_,fun k => (F.mem_box _ (x k)).mpr ?_,?_⟩,?_⟩
  · simpa only [value,z] using ht.1
  · exact (congrArg (fun d : DomainAt T.domains ((U j).scope k) => ((U j).scope k,d.val) ∈ E) (value k)).mpr (ht.2.1 k)
  · intro l k same
    change (U j).scope l = (U j).scope k at same
    have dep (v w : V) (b : DomainAt T.domains v) (c : DomainAt T.domains w)
        (e : v = w) (eqn : b.val = c.val) : (g v b).val = (g w c).val := by
      subst w; exact congrArg (fun d => (g v d).val) (Subtype.ext eqn)
    exact dep _ _ _ _ same (ht.2.2 _ _ same)
  · exact congrArg Subtype.val ((congrArg (g v) (show z i = F.map v b from Subtype.ext e)).trans pin)

theorem reduction {K : StrategyKind (m+2)} (red : StrategyReduction U T.domains (fun v => K.Block (T.op v)) E) :
    StrategyReduction (fun j => F.table (U j)) S.domains (fun v => K.Block (S.op v)) (F.box E) := by
  classical
  have live (v) : (F.map v ⁻¹' domainFiber T.domains E v).Nonempty := by
    obtain ⟨a,ha⟩ := red.fiber_nonempty v
    obtain ⟨b,rfl⟩ := F.onto v a
    exact ⟨b,ha⟩
  refine ⟨Finset.filter_subset ..,F.oneConsistent (le := red.subset) red.one,fun v => ?_,fun v => ?_⟩
  · obtain ⟨b,hb⟩ := live v; exact ⟨b.val,(F.mem_box v b).mpr hb⟩
  · have eqn : domainFiber S.domains (F.box E) v = F.map v ⁻¹' domainFiber T.domains E v :=
      Set.ext (F.mem_box v)
    obtain ⟨a,_⟩ := red.fiber_nonempty v
    let _ : Nonempty (DomainAt T.domains v) := ⟨a⟩
    have full : IsCentral (T.op v) (Set.range (F.map v)) :=
      (Set.range_eq_univ.mpr (F.onto v)) ▸ central_univ (T.special v)
    rw [eqn]
    exact K.trace (L := .central) (T.special v) (S.special v) (F.hom v) full (red.typed v) (live v)

include F in
/-- Safety can be invoked on any compatible surjective presentation of
the parent domains whose rank is available. Subdirectness supplies cycle
consistency and irreducibility on the lifted tables. -/
theorem ranked_hit [Fintype V] [Nonempty V] [Fintype J] {K : StrategyKind (m+2)}
    (nl : K ≠ .linear) (eligible : K = .pc → PCStage S.op)
    (cl : ∀ j, (U j).CompatibleOn T.domains T.op) (sd : SolutionsSubdirect U T.domains)
    (red : StrategyReduction U T.domains (fun v => K.Block (T.op v)) E)
    {w} (uniform : S.InducedBy w) (safe : SafeRestrictionAt A m (shapeRank (domainShapes S.domains))) :
    ∃ s, NetworkSolution U E s := by
  classical
  have onto := F.subdirect sd
  have box := F.reduction red
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨a,ha⟩ := box.inhabited v
  obtain ⟨t,ht,_⟩ := onto v a (box.subset ha)
  obtain ⟨s,hs⟩ := safe _ S rfl uniform (fun j => F.compatible (U j) (cl j)) (subdirect_cycle_consistent onto)
    (subdirect_irreducible onto) K nl eligible box ⟨t,ht⟩
  let z (v) : DomainAt S.domains v := ⟨s v,box.subset (hs.1 v)⟩
  exact ⟨fun v => (F.map v (z v)).val,fun v => (F.mem_box v (z v)).mp (hs.1 v),
    fun j => (F.mem_table _ (fun i => z ((U j).scope i))).mp (hs.2 j)⟩

end ZhukCSP.StrategyStage.DomainSurjections
