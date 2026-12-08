import ZhukCSP.NoSurvivingClass
import ZhukCSP.RetainedPrimeIncidence
import ZhukCSP.EssentialScopes

namespace ZhukCSP.Simplified

variable {V J A Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- Each crucial original row occurs in any cover obstructing a common
anchor class. Its weakened witness lifts coherently, so every essential
original column has an actual occurrence in the retained covering row. -/
theorem retained_common_class_row (F : CompatibleCover net S) (U : ∀ v, Set (DomainAt S.domains v))
    (B : Domains V A) (inside : ∀ v (a : DomainAt S.domains v), a ∈ U v → (v,a.val) ∈ B)
    (z : V) (key : A → Q) (distinct : ∀ r, Function.Injective (net r).scope)
    (normal : ∀ k, Function.Injective (F.child k).scope)
    (crucial : CrucialRows net S.domains S.op {x | ∀ v, x v ∈ U v})
    (miss : ¬ ∃ y ∈ commonClassBox F B z key, y ∈ tableSolutions F.child F.domains) (r : J) :
    ∃ (k : F.Rows) (o : F.map.Origin k), o.index = r ∧ Function.Injective o.columns ∧
      o.pulledRows = (net o.index).typedRows S.domains ∧
      ∀ i, (net o.index).essentialColumn S.domains i → ∃ j, o.columns j = i := by
  classical
  by_contra absent
  obtain ⟨x,bx,rest,weak⟩ := crucial.2 r
  let y : DomainAssignment F.domains := fun v => (F.map.domainEquiv v).symm (x (F.map.parent v))
  apply miss
  refine ⟨y,⟨fun v => inside _ _ (bx _),key (x z).val,fun v e => congrArg (fun u => key (x u).val) e⟩,fun k => ?_⟩
  cases F.map.row k with
  | diagonal u scope row =>
    have eqn : y.values ∘ (F.child k).scope = fun _ => (x u).val :=
      funext fun i => congrArg (fun v => (x v).val) (scope i)
    exact (congrArg (· ∈ (F.child k).rows) eqn).mpr (row _ (x u).property).1
  | weak s cols sc names copy =>
    let o : F.map.Origin k := ⟨s,cols,sc,copy⟩
    have inj : Function.Injective o.columns := fun i j e => normal k
      (names i j ((sc i).trans ((congrArg (net s).scope e).trans (sc j).symm)))
    have le := o.contains_rows (distinct s)
    apply (o.pulled_satisfied x).mp
    by_cases e : s=r
    · subst r
      have strict := lt_of_le_of_ne le (fun eqn => absent ⟨k,o,rfl,inj,eqn.symm,o.hits_essential eqn.symm⟩)
      exact ((net s).mem_onScope _ ((net s).view x)).mp weak _ (o.pulled_closed (F.map.renamed_compatible k (F.closed k))) strict
    · exact le (rest s e)

end ZhukCSP.Simplified
