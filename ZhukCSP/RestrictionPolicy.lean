import ZhukCSP.AlgorithmBounds
import ZhukCSP.NetworkLifting
import ZhukCSP.CycleAlgebra

namespace ZhukCSP.Algorithm

open Search

/-- Mathematical hypotheses of the single-variable restrictions in 5.5
and 5.6. The PC case also requires the absence of absorbing and central
alternatives throughout the instance. -/
structure CutPremises (qs : Input n d) (D : State n d) (c : Move n d)
    (w : Fin n → Op (Fin d) m) (kind : CutKind) : Prop where
  cycle : CycleConsistent (listNetwork qs) D
  irreducible : Irreducible (listNetwork qs) D
  special : ∀ v, SpecialWNU (w v)
  closed : DomainsClosed w D
  tables : ∀ q ∈ qs, q.ClosedRows w
  genuine : (DomainCut.mk kind c.keep).Genuine (w c.var) (fibre D c.var)
  proper : c.keep.Nonempty ∧ c.keep ⊂ fibre D c.var
  pcPriority : kind = .pc → ∀ v (cl : IsSubuniverse (singleAlg (w v)) (fibre D v : Set (Fin d))),
    BinaryFree (singleAlg (subOp cl)) ∧
      ∀ U : Set ↥(fibre D v), Simplified.Central (singleAlg (subOp cl)) U → U.Nonempty → U = Set.univ

/-- The restriction contract for the optimized driver. Each field gives
a solution through one specified proper algebraic block. -/
structure RestrictionLaws (qs : Input n d) (w : Fin n → Op (Fin d) m) : Prop where
  binary : ∀ D c, CutPremises qs D c w .binary → Sat qs D → Sat qs (side D c true)
  central : ∀ D c, CutPremises qs D c w .central → Sat qs D → Sat qs (side D c true)
  pc : ∀ D c, CutPremises qs D c w .pc → Sat qs D → Sat qs (side D c true)

theorem guard_of_zhuk_laws (qs : Input n d) (w : Fin n → Op (Fin d) m) (guard : Guard n d)
    (laws : RestrictionLaws qs w)
    (checked : ∀ D c k, c.kind = some k → nonlinear c.kind = true → guard D c = true →
      CycleConsistent (listNetwork qs) D → CutPremises qs D c w k) : SafeGuard qs guard := by
  intro D c cc nl en sat
  cases e : c.kind with
  | none => simp [nonlinear,e] at nl
  | some k =>
    have h := checked D c k e nl en cc
    cases k with
    | binary => exact laws.binary D c h sat
    | central => exact laws.central D c h sat
    | pc => exact laws.pc D c h sat
    | affine => simp [nonlinear,e] at nl

/-- In the nonfragmented nonlinked case the irreducibility trichotomy
itself supplies the licensed pin, for every nonempty proposed block. -/
theorem guard_nonlinked (qs : Input n d) (guard : Guard n d)
    (checked : ∀ D c, guard D c = true → Irreducible (listNetwork qs) D ∧
      ¬ Fragmented (listNetwork qs) ∧ ¬ InstanceLinked (listNetwork qs) D ∧ Movable D c) :
    SafeGuard qs guard := by
  intro D c _ _ en _
  obtain ⟨irr,nf,nl,h⟩ := checked D c en
  have sd := ((irr _ _ _ _ (projected_refl (listNetwork qs) D)).resolve_left nf).resolve_left nl
  obtain ⟨a,ha,hB⟩ := h.1
  obtain ⟨s,hs,e⟩ := sd c.var a ha
  exact ⟨s,(side_solution_iff ..).mpr ⟨hs,by simpa [e] using hB⟩⟩

theorem solveWith_iff (qs : Input n d) (catalog : Catalog n d) (charts) (guard : Guard n d)
    (safe : SafeGuard qs guard) (D) : solveWith qs catalog charts guard D = true ↔ Sat qs D :=
  run_correct qs catalog charts guard safe _ D (Nat.lt_succ_self _)

end ZhukCSP.Algorithm
