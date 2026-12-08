import ZhukCSP.RetainedCoverTails
import ZhukCSP.BooleanIncidenceLabel
import ZhukCSP.DividingTypeIsomorphisms
import ZhukCSP.PrimeOccurrenceRelaxation

namespace ZhukCSP.ExpandedCover

variable {V W J K A : Type} {S : StrategyStage V A m} {net : J → Table V A}
    {child : K → Table W A} {E : Domains W A} {F : ExpandedCover net S.domains child E} {k : K}
    (o : F.Origin k) (inj : Function.Injective o.columns)
    (same : o.pulledRows = (net o.index).typedRows S.domains) (j : Fin (child k).arity)

include inj same

theorem Origin.retained_rectangle (rect : RectangularAt ((child k).splitRow E j)) :
    RectangularAt ((net o.index).splitRow S.domains (o.columns j)) := by
  intro a b t u at' bt bu
  obtain ⟨a,rfl⟩ := (o.columnEquiv j).surjective a
  obtain ⟨b,rfl⟩ := (o.columnEquiv j).surjective b
  apply (o.split_iff inj same j a u).mpr
  exact rect ((o.split_iff inj same j a t).mp at') ((o.split_iff inj same j b t).mp bt)
    ((o.split_iff inj same j b u).mp bu)

theorem Origin.retained_shared [∀ v, Nonempty (DomainAt S.domains v)]
    (a b : DomainAt E ((child k).scope j)) :
    Shared ((child k).splitRow E j) a b ↔
      Shared ((net o.index).splitRow S.domains (o.columns j)) (o.columnEquiv j a) (o.columnEquiv j b) := by
  constructor
  · rintro ⟨s,as',bs⟩
    obtain ⟨t,rfl⟩ := o.tailProjection_onto inj j s
    exact ⟨t,(o.split_iff inj same j a t).mpr as',(o.split_iff inj same j b t).mpr bs⟩
  · rintro ⟨t,at',bt⟩
    exact ⟨o.tailProjection inj j t,(o.split_iff inj same j a t).mp at',(o.split_iff inj same j b t).mp bt⟩

/-- A perfect incidence of the retained covering row induces a perfect
incidence on the full original row, including omitted tail coordinates. -/
theorem Origin.retained_prime [∀ v, Nonempty (DomainAt S.domains v)]
    (old : OneConsistent net S.domains) (cl : (net o.index).CompatibleOn S.domains S.op)
    (one : OneConsistent child E) (cc : (child k).CompatibleOn E F.stage.op)
    (rect : RectangularAt ((child k).splitRow E j)) :
    let θ := rectangularCongruence ((child k).compatible_splitRow j cc) (splitRow_left_total one k j) rect
    let σ := rectangularCongruence ((net o.index).compatible_splitRow (o.columns j) cl)
      (splitRow_left_total old o.index (o.columns j)) (o.retained_rectangle inj same j rect)
    IrreducibleCongruence θ → PrimeBridgeLabel θ p → IrreducibleCongruence σ ∧ Nonempty (PrimeBridgeLabel σ p) := by
  intro θ σ irr label
  have eqn : θ = σ.pull (o.columnHom j) := Simplified.congruence_ext_rel (o.retained_shared inj same j)
  exact ⟨(Simplified.irreducible_pull_iff (o.columnHom j) (o.columnEquiv j).surjective σ).mp (eqn ▸ irr),
    Simplified.BooleanIncidence.label_of_equiv (o.columnEquiv j) (o.columnHom j) (eqn ▸ label)⟩

end ZhukCSP.ExpandedCover
