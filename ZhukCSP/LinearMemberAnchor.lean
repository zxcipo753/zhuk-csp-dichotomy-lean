import ZhukCSP.ClassForestWitnesses
import ZhukCSP.LastPinBridgeRoute

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}

/-- For each feasible connected linear member its private class locates
a last pin in the tree of some core incidence. Lemma 39 at that incidence
gives the linear type of the dividing congruence. Internal bridges then
give an original-variable route to every incidence of the member. -/
theorem linear_member_anchor (P : DividingClassProblem N S) (F : ScopedSelection N S.domains S.op)
    {q : P.Q} (hq : q ∈ P.classes) (cr : CrucialRows F.core S.domains S.op (P.box q))
    (feasible : ∃ x ∈ tableSolutions F.core S.domains, ∀ v, x v ∈ (P.B v).elts)
    (R : RectangularIncidences F.core S.domains S.op) (conn : ConnectedIncidences R)
    (sd : SolutionsSubdirect F.core S.domains) (linear : ∀ r i, LinearEquality
      (factorOfCongruence (domainAlg S.special ((F.core r).scope i)) (R.con r ((F.core r).scope i))).target) :
    P.kind=.linear ∧ ∀ r i, BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v))
      P.sigma (R.con r ((F.core r).scope i)) := by
  classical
  let G := P.forest F
  obtain ⟨a,ha⟩ := (show ∃ a, (P.z,a) ∈ P.bottom q from hq)
  have atA := (Synchronized.mem_anchorBox P.z P.key _ _).mp ((enforce_spec N _).1 (show (P.z,a) ∈ P.bottom q from ha))
  let b : DomainAt S.domains P.z := ⟨a,(Finset.filter_subset ..) atA.1⟩
  let active : Set G.Vars := {v | Occurs F.core v.1}
  obtain ⟨L,whereL⟩ := P.last_occurrence G q b ((mem_boxDomains b).mp atA.1) (atA.2 rfl) active (P.pin_unused_roots F hq feasible)
    (fun ⟨x,sx,bx,px⟩ => cr.1 (P.forest_to_bottom F q x.values ((P.in_top x).mpr ⟨bx,px⟩) sx))
  obtain ⟨r,i,ei⟩ := whereL
  let u := P.rootCopy F
  let v := (F.core r).scope i
  have name : G.map.parent ((G.child (.inl r)).scope i) = v := (P.member F).forestRoot_name P.trees v
  have same (x : DomainAt G.domains ((G.child (.inl r)).scope i)) : G.valueAt _ name x = u.value v x :=
    Subtype.ext (G.valueAt_val _ name x)
  have shared (x y) : Shared ((G.child (.inl r)).splitRow G.domains i) x y ↔
      (R.con r v).r (G.valueAt _ name x) (G.valueAt _ name y) := by
    rw [same,same]
    exact ((u.incidences R).shared r i x y).symm.trans (by
      change (u.liftCongruences _ (u.var v)).r _ _ ↔ _; rw [u.lift_at]; rfl)
  obtain ⟨ty,path⟩ := L.route (.inl r) i name (R.con r v) (conn.1 r v ⟨i,rfl⟩)
    (P.forest_sd F sd) ((u.incidences R).rect r i) shared (P.forest_core_weak F cr r) (P.branch_path F sd _ _ ei.symm)
  have internal := internal_of_critical R (one_of_solution_subdirect sd) (P.member F).closed conn (row_witness_of_crucial cr)
  exact ⟨ty.mpr (linear r i),fun k j => path.trans (conn.1 r v ⟨i,rfl⟩)
    (F.parent_route P.distinct P.ambient (incidence_route R conn internal ⟨i,rfl⟩ ⟨j,rfl⟩))⟩

end ZhukCSP.Simplified.DividingClassProblem
