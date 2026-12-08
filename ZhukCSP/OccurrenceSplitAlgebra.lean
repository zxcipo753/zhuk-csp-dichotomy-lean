import ZhukCSP.FirstLostCoordinate
import ZhukCSP.SplitAnchorTypes
import ZhukCSP.FiniteStrongBoxes

namespace ZhukCSP.Simplified

/-- A constraint with one occurrence split. The two copies agree modulo the
incidence kernel exactly on the original solutions. The coordinate maps of
the original solutions are surjective before any parent box is imposed. -/
structure OccurrenceSplit {I : Type} (Y : I → StrategyCarrier m) (u : I) (F : Factor (Y u)) where
  world : StrategyCarrier m
  original : StrategyCarrier m
  coord : ∀ i, world → Y i
  coordHom : ∀ i, world.Hom (Y i) (coord i)
  spare : world → Y u
  spareHom : world.Hom (Y u) spare
  embed : original → world
  embedHom : original.Hom world embed
  onto : ∀ i, Function.Surjective (coord i ∘ embed)
  diagonal : ∀ o, spare (embed o) = coord u (embed o)
  restore : ∀ w, F.map (coord u w) = F.map (spare w) →
    ∃ o, ∀ i, coord i (embed o) = coord i w
  star : ∀ w, congruenceStar F.kernel (coord u w) (spare w)

namespace OccurrenceSplit

variable {I : Type} {Y : I → StrategyCarrier m} {u : I} {F : Factor (Y u)} (S : OccurrenceSplit Y u F)

theorem coord_onto (i) : Function.Surjective (S.coord i) :=
  fun a => by obtain ⟨o,eq⟩ := S.onto i a; exact ⟨S.embed o,eq⟩

theorem spare_onto : Function.Surjective S.spare := by
  intro a; obtain ⟨o,eq⟩ := S.onto u a; exact ⟨S.embed o,(S.diagonal o).trans eq⟩

def inside (P : ∀ i, Subalg (Y i)) (w : S.world) := ∀ i, S.coord i w ∈ (P i).elts

def aligned (R : Subalg S.world) (P : ∀ i, Subalg (Y i)) :=
  ∃ o, S.inside P (S.embed o) ∧ ∃ w ∈ R.elts, F.map (S.spare w) = F.map (S.coord u (S.embed o))

/-- Witnesses for comparing two coordinate pins may be chosen independently
on the split and original instances except for their common quotient label. -/
noncomputable abbrev joined : StrategyCarrier m :=
  (S.world.prod S.original).sub {z | F.map (S.spare z.1) = F.map (S.coord u (S.embed z.2))} (by
    intro k x hx
    let l := StrategyCarrier.hom_comp F.hom S.spareHom
    let r := StrategyCarrier.hom_comp (StrategyCarrier.hom_comp F.hom (S.coordHom u)) S.embedHom
    exact (l k _).trans ((congrArg F.target.op (funext hx)).trans (r k _).symm))

def left (w : S.joined) := w.val.1
def right (w : S.joined) := w.val.2

theorem left_onto : Function.Surjective S.left := by
  intro w; obtain ⟨o,e⟩ := S.onto u (S.spare w)
  exact ⟨⟨(w,o),congrArg F.map e.symm⟩,rfl⟩

def copy (o : S.original) : S.joined := ⟨(S.embed o,o),congrArg F.map (S.diagonal o)⟩

theorem right_onto : Function.Surjective S.right := fun o => ⟨S.copy o,rfl⟩

end OccurrenceSplit
end ZhukCSP.Simplified
