import ZhukCSP.CoverClassSpectra
import ZhukCSP.CoverPrimeRestriction
import ZhukCSP.Theorem39

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- The two structural alternatives of 41. The failure of subdirectness
is tested in the linked component. Cruciality is tested in the whole
expanded covering in the pullback of the original reduction. -/
inductive CrucialCoverAlternative (net : J → Table V A) (S : StrategyStage V A m)
    (U : ∀ v, Set (DomainAt S.domains v)) : Prop
  | connected (H : RectangularIncidences net S.domains S.op) (conn : ConnectedIncidences H)
      (sd : SolutionsSubdirect net S.domains)
      (linear : ∀ r i, LinearEquality (factorOfCongruence (domainAlg S.special ((net r).scope i))
        (H.con r ((net r).scope i))).target)
  | covered (F : CompatibleCover net S) (Ω : Set F.Rows)
      (normal : ∀ k ∈ Ω, Function.Injective (F.child k).scope)
      (H : RectangularIncidences (fun r : Ω => F.child r.val) F.domains F.map.stage.op)
      (conn : ConnectedIncidences H) (linked : InstanceLinked (fun r : Ω => F.child r.val) F.domains)
      (missing : ¬ SolutionsSubdirect (fun r : Ω => F.child r.val) F.domains)
      (crucial : CrucialRows F.child F.domains F.map.stage.op
        {x | ∀ v, F.map.domainEquiv v (x v) ∈ U (F.map.parent v)})

def CompatibleCover.onRows (F : CompatibleCover net S) (Ω : Set F.Rows) :
    ExpandedCover net S.domains (fun r : Ω => F.child r.val) F.domains :=
  ⟨F.map.parent,F.map.domain,fun r => F.map.row r.val⟩

/-- A crucial network over a live box has an incidence unless the
unrestricted network is unsatisfiable. This also handles nullary rows. -/
theorem exists_crucial_incidence {box : Set (DomainAssignment S.domains)}
    (c : CrucialRows net S.domains S.op box) (live : box.Nonempty) (sat : (tableSolutions net S.domains).Nonempty) :
    ∃ r : J, Nonempty (Fin (net r).arity) := by
  obtain ⟨x,bx⟩ := live; obtain ⟨s,ss⟩ := sat
  by_contra! no
  exact c.1 ⟨x,bx,fun r => (congrArg (· ∈ (net r).rows)
    (show x.values ∘ (net r).scope = s.values ∘ (net r).scope from funext fun i => isEmptyElim i)).mpr (ss r)⟩

end ZhukCSP.Simplified
