import ZhukCSP.CoveredLocalPins
import ZhukCSP.RootIncidenceTransport
import ZhukCSP.TreeAttachmentLifting
import ZhukCSP.PCClassTreeReduction

namespace ZhukCSP.Simplified

variable {V J A Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- A covering crucial in the maximal tree reduction of the missing PC
class. Its attachment is taken over the preceding covering, whose variable
set indexes both the reduction and the support trees. -/
structure CrucialAttachment (L : CompatibleCover net S) (u : V) (key : A → Q) (q : Q) where
  D : Domains L.Vars A
  tree : ∀ v, SupportTree L.child v
  U : ∀ v, Subalg (domainAlg L.map.stage.special v)
  top : ∀ v a, (v,a) ∈ D ↔ (v,a) ∈ L.domains ∧ (L.map.parent v = u → key a = q)
  test : ∀ v (a : DomainAt L.domains v), (tree v).Holds D a.val ↔ a ∈ (U v).elts
  F : CompatibleCover L.child L.map.stage
  bad : CrucialRows F.child F.domains F.map.stage.op
    {x | ∀ v, F.map.domainEquiv v (x v) ∈ (U (F.map.parent v)).elts}

namespace CrucialAttachment

variable {L : CompatibleCover net S} {u : V} {key : A → Q} {q : Q} (H : CrucialAttachment L u key q)

noncomputable abbrev cover := L.follow (H.F.attachTrees H.tree L.closed)

theorem spectrum_inclusion : L.spectrum u key ⊆ H.cover.spectrum u key :=
  CompatibleCover.spectrum_mono L H.cover (H.F.forestMap H.tree) (fun _ => rfl) _ _

theorem misses_class : q ∉ H.cover.spectrum u key := by
  rintro ⟨s,sol,pinned⟩
  have child : ∀ p, (p,s p) ∈ H.F.forestDomains H.tree H.D := fun p =>
    (H.F.mem_forestDomains _ _ _).mpr ((H.top _ _).mpr
      ⟨(H.F.mem_forestDomains _ _ _).mp (sol.1 p),pinned p⟩)
  obtain ⟨real,head⟩ := (H.F.forest_solution H.tree H.D s).mp ⟨child,sol.2⟩
  let x : DomainAssignment H.F.domains := fun v => ⟨s (H.F.forestRoot H.tree v),
    (H.F.forestRoot_domain _ _ _).mp (sol.1 _)⟩
  refine H.bad.1 ⟨x,fun v => ?_,head⟩
  exact (H.test _ _).mp (((H.tree _).holds_iff_realizes _).mpr ⟨_,real v,rfl⟩)

theorem weakened_at_class (r : H.F.Rows) :
    ∃ x : DomainAssignment H.cover.domains, (∀ v, H.cover.map.parent v = u → key (x v).val = q) ∧
      (∀ j, j ≠ Sum.inl r → (H.cover.child j).Satisfied x.values) ∧
      ((H.cover.child (.inl r)).cover H.cover.map.stage.op).Satisfied x.values := by
  obtain ⟨y,inside,others,weak⟩ := H.bad.2 r
  have le : H.D ⊆ L.domains := fun _ h => ((H.top _ _).mp h).1
  obtain ⟨s,dom,rest,out⟩ := H.F.forest_weakened_solution H.tree le r y
    (fun v => (H.test _ _).mpr (inside v)) others weak
  have mem (p) := (H.top _ _).mp ((H.F.mem_forestDomains _ _ _).mp (dom p))
  exact ⟨fun p => ⟨s p,(H.F.mem_forestDomains _ _ _).mpr (mem p).1⟩,fun p => (mem p).2,rest,out⟩

/-- At each copied incidence the compatible relation, its irreducibility,
its linear type and any selected prime label survive the addition of trees. -/
theorem root_incidence (one : OneConsistent H.F.child H.F.domains)
    (base : OneConsistent H.cover.child H.cover.domains) (r : H.F.Rows) (i : Fin (H.F.child r).arity)
    (rect : RectangularAt ((H.F.child r).splitRow H.F.domains i)) :
    ∃ R : RectangularAt ((H.cover.child (.inl r)).splitRow H.cover.domains i),
      let σ := rectangularCongruence ((H.F.child r).compatible_splitRow i (H.F.closed r)) (splitRow_left_total one r i) rect
      let θ := rectangularCongruence ((H.cover.child (.inl r)).compatible_splitRow i (H.cover.closed (.inl r)))
        (splitRow_left_total base (.inl r) i) R
      (LinearEquality (factorOfCongruence (domainAlg H.F.map.stage.special _) σ).target →
        LinearEquality (factorOfCongruence (domainAlg H.cover.map.stage.special _) θ).target) ∧
      (IrreducibleCongruence σ → IrreducibleCongruence θ) ∧ ∀ p, PrimeBridgeLabel σ p → Nonempty (PrimeBridgeLabel θ p) := by
  exact root_incidence_transport H.F.map.stage.special H.cover.map.stage.special (H.F.forestRoot H.tree)
    (H.F.forestRoot_domain H.tree) (H.F.forestRoot_op H.tree) _ i (H.F.closed r) (H.cover.closed (.inl r))
    (splitRow_left_total one r i) (splitRow_left_total base (.inl r) i) rect

end CrucialAttachment
end ZhukCSP.Simplified
