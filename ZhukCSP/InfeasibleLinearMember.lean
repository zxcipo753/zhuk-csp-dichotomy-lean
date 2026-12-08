import ZhukCSP.ClassMemberIncidences

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}

/-- If one connected linear weakening is already infeasible in the
unpinned parent, every original row is retained by that member. Its
incidence paths therefore connect the entire original instance. -/
theorem infeasible_linear_member (P : DividingClassProblem N S) (F : ScopedSelection N S.domains S.op)
    {q : P.Q} (hq : q ∈ P.classes) (cr : CrucialRows F.core S.domains S.op (P.box q))
    (lin : ConnectedLinear F.core S)
    (absent : ¬ ∃ x ∈ tableSolutions F.core S.domains, ∀ v, x v ∈ (P.B v).elts) :
    CrucialCoverAlternative N S (fun v => (P.B v).elts) := by
  classical
  obtain ⟨R,conn,sd,linear⟩ := lin
  let K := F.coreCover P.distinct P.ambient
  obtain ⟨H,_⟩ := canonical_crucial_incidences P.closed P.cycle.1 P.distinct P.essential P.crucial (fun r i => P.cuts r {i})
  obtain ⟨a,ha⟩ := P.ambient P.z
  obtain ⟨x,sx,_⟩ := sd P.z a ha
  obtain ⟨s,⟨j⟩⟩ := exists_crucial_incidence (S := S) cr (P.box_live hq) ⟨fun v => ⟨x v,sx.1 v⟩,sx.2⟩
  have internal := internal_of_critical R (one_of_solution_subdirect sd) K.closed conn (row_witness_of_crucial cr)
  let u := (F.core s).scope j
  let σ := R.con s u
  have each (r : J) (i : Fin (N r).arity) :
      LinearEquality (factorOfCongruence (domainAlg S.special ((N r).scope i)) (H.con r ((N r).scope i))).target ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) σ (H.con r ((N r).scope i)) := by
    obtain ⟨k,e,same⟩ := F.retains (box := {x | ∀ v, x v ∈ (P.B v).elts})
      (fun ⟨x,bx,sol⟩ => absent ⟨x,(F.core_solution P.distinct x).mpr sol,bx⟩) r (P.crucial.2 r)
    subst r
    let o := F.coreOrigin P.distinct P.ambient k
    obtain ⟨l,rfl⟩ := o.hits_essential ((F.core_pull P.distinct P.ambient k).trans same) i (P.essential _ i)
    have transfer := F.coreIncidence P.distinct P.ambient R H k same l
    change LinearEquality (factorOfCongruence (domainAlg S.special ((F.core k).scope l)) (H.con (F.origin k) ((F.core k).scope l))).target ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) σ (H.con (F.origin k) ((F.core k).scope l))
    rw [← transfer]
    exact ⟨linear k l,F.parent_route P.distinct P.ambient (incidence_route R conn internal ⟨j,rfl⟩ ⟨l,rfl⟩)⟩
  apply alternative_of_dividing_routes P.closed P.cycle P.irreducible P.distinct P.inhabited P.crucial H
    (conn.1 s u ⟨j,rfl⟩) (fun r i => (each r i).1)
  rintro r _ ⟨i,rfl⟩; exact (each r i).2

end ZhukCSP.Simplified.DividingClassProblem
