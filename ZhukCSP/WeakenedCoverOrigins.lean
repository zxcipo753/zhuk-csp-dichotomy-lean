import ZhukCSP.CrucialCoverOrigins
import ZhukCSP.MinimalCoverStages

namespace ZhukCSP.ExpandedCover

variable {V W J K A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    {child : K → Table W A} {E : Domains W A} (F : ExpandedCover net S.domains child E)

omit [Fintype A] in
theorem renamed_compatible (k : K) (cl : (child k).CompatibleOn E F.stage.op) :
    ((child k).renameOn F.parent).CompatibleOn S.domains S.op := by
  intro x h
  let y (l : Fin (m+2)) (i : Fin (child k).arity) := (F.domainEquiv ((child k).scope i)).symm (x l i)
  exact cl y h

/-- If every original row is weakened and the result is subdirect, a
non-subdirect expanded covering must retain a literal original relation on
its chosen columns. The columns form an embedding on normalized scopes. -/
theorem retained_of_weakened_subdirect (distinct : ∀ j, Function.Injective (net j).scope)
    (childDistinct : ∀ k, Function.Injective (child k).scope) (cl : ∀ k, (child k).CompatibleOn E F.stage.op)
    (all : SolutionsSubdirect (fun j => (net j).cover S.op) S.domains)
    (missing : ¬ SolutionsSubdirect child E) :
    ∃ (k : K) (o : F.Origin k), Function.Injective o.columns ∧ o.pulledRows = (net o.index).typedRows S.domains := by
  classical
  by_contra absent
  apply missing
  intro v a va
  obtain ⟨s,hs,se⟩ := all (F.parent v) a ((F.domain _ _).mp va)
  let x : DomainAssignment S.domains := fun j => ⟨s j,hs.1 j⟩
  refine ⟨s ∘ F.parent,⟨fun j => (F.domain j _).mpr (hs.1 _),fun k => ?_⟩,se⟩
  cases F.row k with
  | diagonal u scope row =>
    have eqn : (s ∘ F.parent) ∘ (child k).scope = fun _ => s u := funext fun i => congrArg s (scope i)
    exact (congrArg (· ∈ (child k).rows) eqn).mpr ((row _ (hs.1 u)).1)
  | weak r cols sc names rows =>
    let o : F.Origin k := ⟨r,cols,sc,rows⟩
    have inj : Function.Injective o.columns := fun i j h => childDistinct k
      (names i j ((sc i).trans ((congrArg (net r).scope h).trans (sc j).symm)))
    have strict := lt_of_le_of_ne (o.contains_rows (distinct r)) (fun e => absent ⟨k,o,inj,e.symm⟩)
    have mem := ((net r).mem_onScope _ ((net r).view x)).mp (hs.2 r)
    exact (o.pulled_satisfied x).mp (mem _ (o.pulled_closed (F.renamed_compatible k (cl k))) strict)

end ZhukCSP.ExpandedCover
