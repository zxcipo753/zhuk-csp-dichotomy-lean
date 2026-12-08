import ZhukCSP.StructuralCoverInduction
import ZhukCSP.PCClassTreeReduction
import ZhukCSP.AttachedPCWitnesses

namespace ZhukCSP.Simplified

/-- The one structural construction used on different finite variable sets
by the PC covering argument. The operation arity and value carrier stay fixed. -/
def UniformFreeParentStep (m : Nat) (A : Type) [Fintype A] : Prop :=
  ∀ {W : Type} [Fintype W] (stage : StrategyStage W A m) [∀ v, Nonempty (DomainAt stage.domains v)],
    FreeParentCoverStep stage

variable {V J A Q : Type} [Fintype V] [Fintype A] [Fintype J] {S : StrategyStage V A m}
    {net : J → Table V A} [∀ v, Nonempty (DomainAt S.domains v)]

/-- Apply the structural theorem to the crucial weakening of the maximal
cover, in the one-consistent box defined by its own trees. The two outputs
record exactly the core row data used in the two PC arguments. -/
theorem pc_attachment_alternative (build : UniformFreeParentStep m A)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) (L : CompatibleCover net S) (distinct : ∀ r, Function.Injective (L.child r).scope)
    (u : V) {C : Subalg (domainAlg S.special u)} (step : Step (.factor .pc) C (Subalg.full _))
    (key : A → Q) (q : Q) (pin : ∀ a : DomainAt S.domains u, a ∈ C.elts ↔ key a.val = q)
    (old : (tableSolutions net S.domains).Nonempty) (absent : q ∉ L.spectrum u key) :
    ∃ H : CrucialAttachment L u key q,
      (∃ (sd : SolutionsSubdirect H.F.child H.F.domains) (r : H.F.Rows) (i : Fin (H.F.child r).arity)
          (R : RectangularAt ((H.F.child r).splitRow H.F.domains i)),
        LinearEquality (factorOfCongruence (domainAlg H.F.map.stage.special _)
          (rectangularCongruence ((H.F.child r).compatible_splitRow i (H.F.closed r))
            (splitRow_left_total (one_of_solution_subdirect sd) r i) R)).target) ∨
      ∃ (Ω : Set H.F.Rows) (P : RectangularIncidences (fun r : Ω => H.F.child r.val) H.F.domains H.F.map.stage.op),
        ConnectedIncidences P ∧ InstanceLinked (fun r : Ω => H.F.child r.val) H.F.domains ∧
        ¬ SolutionsSubdirect (fun r : Ω => H.F.child r.val) H.F.domains := by
  classical
  let _ := L.finiteVars; let _ := Fintype.ofFinite L.Vars
  let _ := L.finiteRows; let _ := Fintype.ofFinite L.Rows
  obtain ⟨s,ss⟩ := old
  have os : NetworkSolution net S.domains s.values := ⟨fun v => (s v).property,ss⟩
  have ls := L.map.solution os
  let _ (v) : Nonempty (DomainAt L.map.stage.domains v) := ⟨⟨_,ls.1 v⟩⟩
  obtain ⟨D,tree,U,top,test,base,one⟩ := pc_class_tree_reduction cl cc L u step key q pin
  let T := L.map.stage
  let box : Set (DomainAssignment L.domains) := {x | ∀ v, x v ∈ (U v).elts}
  have miss : ¬ ∃ x ∈ box, x ∈ tableSolutions L.child L.domains := by
    rintro ⟨x,bx,sx⟩
    exact absent ⟨x.values,⟨fun v => (x v).property,sx⟩,fun v => ((top _ _).mp
      ((tree v).root_mem ((test v (x v)).mpr (bx v)))).2⟩
  choose a ha using fun v => (U v).live
  obtain ⟨K,fin,N,G,same,inj,ess,closed,bad⟩ := select_essential_crucial (S := T) distinct L.closed (box := box) ⟨a,ha⟩ miss
  let _ : Finite K := fin
  obtain ⟨parent,dom,rows⟩ := G
  change parent = id at same
  subst parent
  let G : ExpandedCover L.child L.domains N L.domains := ⟨id,fun _ _ => Iff.rfl,rows⟩
  let F : CompatibleCover L.child T := ⟨_,K,L.finiteVars,fin,N,L.domains,G,closed⟩
  have ce := (L.map.comp G).inherits_of_solution cc irr os
  have red := cover_one_on_same_variables G rfl (Finset.filter_subset ..) one
  have alt := (structure_below_of_free_parent (build T) _ N U (Nat.lt_succ_self _) inj ess closed ce.1 ce.2 base red bad).2
  cases alt with
  | connected P conn sd linear =>
    have sat := G.solution ls
    obtain ⟨x,sx⟩ := (show (tableSolutions N L.domains).Nonempty from ⟨fun v => ⟨_,sat.1 v⟩,sat.2⟩)
    obtain ⟨r,⟨i⟩⟩ := exists_crucial_incidence (S := T) bad ⟨a,ha⟩ ⟨x,sx⟩
    let B : CrucialAttachment L u key q := ⟨D,tree,U,top,test,F,bad⟩
    have lin := linear r i
    rw [incidence_canonical P (one_of_solution_subdirect sd) closed r i] at lin
    exact ⟨B,Or.inl ⟨sd,r,i,P.rect r i,lin⟩⟩
  | covered N' Ω _ P conn lk missing crucial =>
    let F' := F.follow N'
    let B : CrucialAttachment L u key q := ⟨D,tree,U,top,test,F',crucial⟩
    exact ⟨B,Or.inr ⟨Ω,P,conn,lk,missing⟩⟩

end ZhukCSP.Simplified
