import ZhukCSP.CrucialOverlapConnectivity

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- The last connectivity argument in structural Case 2 of Theorem 41.
A bridge tracking a walk from the fixed anchor to each incidence suffices.
Failure of subdirectness yields (1c) using the identity covering. -/
theorem alternative_of_dividing_routes (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) (irr : Irreducible net S.domains)
    (inj : ∀ r, Function.Injective (net r).scope) (live : ∀ r, ∃ t, (net r).Valid S.domains t)
    {U : ∀ v, Set (DomainAt S.domains v)} (bad : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ U v})
    (H : RectangularIncidences net S.domains S.op) {z} {σ : Congruence (singleAlg (S.op z))}
    (si : IrreducibleCongruence σ)
    (linear : ∀ r i, LinearEquality (factorOfCongruence (domainAlg S.special ((net r).scope i)) (H.con r ((net r).scope i))).target)
    (routes : ∀ r v, (net r).mentions v → BridgeRoute net (D := S.domains) (M := fun v => singleAlg (S.op v)) σ (H.con r v)) :
    CrucialCoverAlternative net S U := by
  classical
  have nf := crucial_unfragmented bad
  have conn : ConnectedIncidences H := by
    refine ⟨?_,overlap_connects H nf (fun r => crucial_nonempty_scope bad r (live r)) (adjacency_of_anchor_paths si H cc routes)⟩
    rintro r _ ⟨i,rfl⟩
    let θ := H.con r ((net r).scope i)
    let F := factorOfCongruence (domainAlg S.special _) θ
    have equal : F.kernel = θ := congruence_ext_rel (factor_kernel_iff (X := domainAlg S.special ((net r).scope i)) θ)
    change IrreducibleCongruence θ
    exact equal ▸ F.irreducible_iff.mpr (linear r i).1
  by_cases sd : SolutionsSubdirect net S.domains
  · exact .connected H conn sd linear
  let F : CompatibleCover net S := .identity cl
  let Ω : Set J := Set.univ
  let sub (r : Ω) := net r.val
  let H' : RectangularIncidences sub S.domains S.op := ⟨fun r => H.con r.val,fun r => H.shared r.val,fun r => H.rect r.val⟩
  have non : ¬ SolutionsSubdirect sub S.domains := fun all => sd (fun v a h => by
    obtain ⟨x,sol,e⟩ := all v a h; exact ⟨x,⟨sol.1,fun r => sol.2 ⟨r,trivial⟩⟩,e⟩)
  have nc : ¬ Fragmented sub := fun ⟨P,⟨x,hx,k,i,ei⟩,⟨y,hy,j,l,el⟩,split⟩ =>
    nf ⟨P,⟨x,hx,k.val,i,ei⟩,⟨y,hy,j.val,l,el⟩,fun r => split ⟨r,trivial⟩⟩
  let _ := Fintype.ofFinite Ω
  have proj : ProjectedInstance net S.domains sub S.domains := by
    refine ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl,fun r => ⟨r.val,id,fun _ => rfl,fun _ => ?_⟩⟩
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,rfl⟩ => h⟩
  have link := ((irr _ _ _ _ proj).resolve_left nc).resolve_right non
  refine .covered F Ω (fun r _ => inj r) H' ⟨fun r => conn.1 r.val,?_⟩ link non bad
  exact overlap_connects H' nc (fun r => crucial_nonempty_scope bad r.val (live r.val))
    (fun r s v => adjacency_of_anchor_paths si H cc routes r.val s.val v)

end ZhukCSP.Simplified
