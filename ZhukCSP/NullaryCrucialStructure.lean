import ZhukCSP.CrucialStructuralBase

namespace ZhukCSP.Simplified

variable {V J A : Type} [Finite V] [Finite J] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- If an ambient table has no valid tuple, one-consistency makes it
nullary. Cruciality makes it the only constraint. This separates the
degenerate case allowed by the finite table encoding. -/
theorem nullary_crucial_structure (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent net S.domains) {U : ∀ v, Set (DomainAt S.domains v)}
    (bad : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ U v}) {r : J} (empty : ¬ ∃ t, (net r).Valid S.domains t) :
    (∀ j L, cornerExtension L ((net j).typedRows S.domains) = (net j).typedRows S.domains) ∧
      CrucialCoverAlternative net S U := by
  classical
  have unique (j : J) : j = r := by
    by_contra ne
    obtain ⟨x,_,other,_⟩ := bad.2 j
    exact empty ⟨_,other r (Ne.symm ne),fun i => (x _).property,fun _ _ e => congrArg x.values e⟩
  have none (j : J) (i : Fin (net j).arity) : False := by
    obtain rfl := unique j
    let a := Classical.choice (inferInstance : Nonempty (DomainAt S.domains ((net j).scope i)))
    obtain ⟨t,h,_⟩ := cc.1 _ a.property j i rfl
    exact empty ⟨t,h⟩
  have rect (j) (L) : cornerExtension L ((net j).typedRows S.domains) = (net j).typedRows S.domains := by
    apply Set.Subset.antisymm _ (cornerExtension_contains ..)
    rintro a ⟨b,_,hb,_⟩
    have e : b = a := funext fun i => (none j i).elim
    exact e ▸ hb
  refine ⟨rect,?_⟩
  let H : RectangularIncidences net S.domains S.op :=
    ⟨fun _ _ => equalityCongruence _,fun j i => (none j i).elim,fun j i => (none j i).elim⟩
  have conn : ConnectedIncidences H := ⟨fun j _ ⟨i,_⟩ => (none j i).elim,fun j k => by
    have e := (unique j).trans (unique k).symm; subst k; exact Relation.ReflTransGen.refl⟩
  by_cases sd : SolutionsSubdirect net S.domains
  · exact .connected H conn sd (fun j i => (none j i).elim)
  let K : CompatibleCover net S := .identity cl
  let Ω : Set K.Rows := Set.univ
  let H' : RectangularIncidences (fun j : Ω => K.child j.val) K.domains K.map.stage.op :=
    ⟨fun j => H.con j.val,fun j => H.shared j.val,fun j => H.rect j.val⟩
  refine .covered K Ω (fun j _ {i} => (none j i).elim) H'
    ⟨fun j _ ⟨i,_⟩ => (none j.val i).elim,fun j k => ?_⟩
    (fun _ ⟨j,i,_⟩ => (none j.val i).elim) (fun all => sd ?_) bad
  · have e : j=k := Subtype.ext ((unique j.val).trans (unique k.val).symm)
    subst k; exact Relation.ReflTransGen.refl
  · intro v a va
    obtain ⟨x,sol,atv⟩ := all v a va
    exact ⟨x,⟨sol.1,fun j => sol.2 ⟨j,trivial⟩⟩,atv⟩

end ZhukCSP.Simplified
