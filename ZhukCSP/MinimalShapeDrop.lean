import ZhukCSP.RankedSafeRestriction

namespace ZhukCSP.StrategyStage

/-- The preimage of a domain block under a surjection has the same type.
For linear blocks, every prime coordinate downstairs is still onto after
composition and therefore occurs in the defining intersection upstairs. -/
theorem domainBlock_preimage_onto [Fintype X] [Fintype Y] {v : Op X (m+2)} {w : Op Y (m+2)}
    (hv : SpecialWNU v) (hw : SpecialWNU w) {f : X → Y} (hom : AlgHom (singleAlg v) (singleAlg w) f)
    (onto : Function.Surjective f) {K : StrategyKind (m+2)} {B : Set Y} (block : DomainBlock K w B)
    (ne : B.Nonempty) : DomainBlock K v (f ⁻¹' B) := by
  obtain ⟨b,hb⟩ := ne
  obtain ⟨a,eqn⟩ := onto b
  have hit : (f ⁻¹' B).Nonempty := ⟨a,(congrArg (· ∈ B) eqn).mpr hb⟩
  let : Nonempty Y := ⟨b⟩
  have full : IsCentral w (Set.range f) := (Set.range_eq_univ.mpr onto) ▸ central_univ hw
  have trace := K.trace (L := .central) hw hv hom full (domainBlock_typed hw.1.2.1 block ⟨b,hb⟩) hit
  cases K with
  | binary | central | pc => exact trace
  | linear =>
    refine ⟨fun s x hx => ?_,fun c d h hc => block.2 (f c) (f d) ?_ hc⟩
    · change f ((singleAlg v).op s x) ∈ B
      rw [hom]; exact block.1 s _ hx
    · intro p _ g sur map
      exact h p (g ∘ f) (sur.comp onto) (fun s x => (congrArg g (hom s x)).trans (map s _))

theorem MinimalDomainStep.strict_rank [Fintype V] [Fintype A] {S : StrategyStage V A m} {E}
    (step : MinimalDomainStep S E) (proper : E ⊂ S.domains) {w} (uniform : S.InducedBy w) :
    shapeRank (domainShapes E) < shapeRank (domainShapes S.domains) := by
  classical
  have iffFull (v) : rawDomain E v = rawDomain S.domains v ↔ domainFiber S.domains E v = Set.univ := by
    constructor
    · intro e; apply Set.eq_univ_iff_forall.mpr; intro a
      exact mem_rawDomain.mp ((congrArg (a.val ∈ ·) e).mpr (mem_rawDomain.mpr a.property))
    · intro e; ext a; simp only [mem_rawDomain]
      exact ⟨fun h => step.subset h,fun h => (Set.eq_univ_iff_forall.mp e) ⟨a,h⟩⟩
  apply shapeRank_strict_of_shared_drop proper
  intro u v eqn moved stayed
  have same (a : A) : (u,a) ∈ S.domains ↔ (v,a) ∈ S.domains :=
    mem_rawDomain.symm.trans ((congrArg (a ∈ ·) eqn).to_iff.trans mem_rawDomain)
  let f (x : DomainAt S.domains v) : DomainAt S.domains u := ⟨x.val,(same _).mpr x.property⟩
  have onto : Function.Surjective f := fun x => ⟨⟨x.val,(same _).mp x.property⟩,Subtype.ext rfl⟩
  have hom : AlgHom (singleAlg (S.op v)) (singleAlg (S.op u)) f := fun _ x =>
    Subtype.ext ((uniform v x).trans (uniform u (f ∘ x)).symm)
  let B := domainFiber S.domains E u
  have typed := domainBlock_preimage_onto (S.special v) (S.special u) hom onto (step.minimal u).1.2 (step.minimal u).1.1
  obtain ⟨b,hb⟩ := (step.minimal u).1.1
  obtain ⟨a,e⟩ := onto b
  have ne : (f ⁻¹' B).Nonempty := ⟨a,(congrArg (· ∈ B) e).mpr hb⟩
  have full := (iffFull v).mp stayed
  have all : domainFiber S.domains E v ⊆ f ⁻¹' B := (step.minimal v).2 ⟨ne,typed⟩ (full ▸ Set.subset_univ _)
  apply moved; apply (iffFull u).mpr; apply Set.eq_univ_iff_forall.mpr
  intro c; obtain ⟨d,rfl⟩ := onto c
  exact all (Set.eq_univ_iff_forall.mp full d)

end ZhukCSP.StrategyStage
