import ZhukCSP.OriginalClassIncidences
import ZhukCSP.InfeasibleLinearMember

namespace ZhukCSP.Simplified

variable {V A J : Type} [Fintype V] [Fintype A] [Fintype J]
    {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A}

/-- The surviving-class alternative. For each original row, use the class
of the assignment supplied by weakening that row. Some selected member
misses this class. Its forest locates an incidence of the original row. -/
theorem DividingClassProblem.alternative (P : DividingClassProblem N S) :
    CrucialCoverAlternative N S (fun v => (P.B v).elts) := by
  classical
  obtain ⟨I,F,non,empty,priv,lower⟩ := P.family
  by_cases all : ∀ i, ConnectedLinear (F i).core S
  · by_cases feas : ∀ i, ∃ x ∈ tableSolutions (F i).core S.domains, ∀ v, x v ∈ (P.B v).elts
    · obtain ⟨H,ir⟩ := canonical_crucial_incidences P.closed P.cycle.1 P.distinct P.essential P.crucial
        (fun r i => P.cuts r {i})
      have each (r : J) (j : Fin (N r).arity) :
          LinearEquality (factorOfCongruence (domainAlg S.special _) (H.con r ((N r).scope j))).target ∧
          BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) P.sigma (H.con r ((N r).scope j)) := by
        obtain ⟨x,bx,rest,weak⟩ := P.crucial.2 r
        let b := P.key (x P.z).val
        have missing : ∃ i : I, ¬ ∃ y ∈ P.box b, y ∈ tableSolutions (F i).core S.domains := by
          apply Classical.not_forall.mp
          intro hit
          obtain ⟨i,hi⟩ := non
          obtain ⟨y,by',_⟩ := hit ⟨i,hi⟩
          exact empty ⟨b,⟨(y P.z).val,by' P.z⟩,hit⟩
        obtain ⟨i,absent⟩ := missing
        obtain ⟨R,conn,sd,lin⟩ := all i
        obtain ⟨q,hq,cr,_⟩ := priv i
        obtain ⟨kind,paths⟩ := P.linear_member_anchor (F i) hq cr (feas i) R conn sd lin
        exact P.original_class_incidence r j x bx rest weak (F i) absent R sd lin kind paths H ir
      apply alternative_of_dividing_routes P.closed P.cycle P.irreducible P.distinct P.inhabited P.crucial H
        (dividing_tag_star P.divides).1 (fun r i => (each r i).1)
      rintro r _ ⟨i,rfl⟩
      exact (each r i).2
    · obtain ⟨i,missing⟩ := Classical.not_forall.mp feas
      obtain ⟨q,hq,cr,_⟩ := priv i
      exact P.infeasible_linear_member (F i) hq cr (all i) missing
  · obtain ⟨i,fail⟩ := Classical.not_forall.mp all
    exact P.failed_member F i empty (priv i) (lower i) fail

/-- The structural step for a free parent, uniformly on finite stages of
the indicated arity. Its induction premise is used only on smaller boxes. -/
theorem free_parent_cover_step (T : StrategyStage V A m) [∀ v, Nonempty (DomainAt T.domains v)] :
    FreeParentCoverStep T := by
  classical
  intro J fin N B di ess cl cc irr root free one crucial cuts z C t sigma kind edge live below
  let _ := Fintype.ofFinite J
  by_cases rows : ∀ r, ∃ s, (N r).Valid T.domains s
  · let P : DividingClassProblem N T :=
      ⟨B,di,ess,cl,cc,irr,rows,root,free,one,crucial,cuts,z,C,t,sigma,kind,edge,live,below⟩
    exact P.alternative
  · obtain ⟨r,absent⟩ := Classical.not_forall.mp rows
    exact (nullary_crucial_structure cl cc crucial absent).2

end ZhukCSP.Simplified
