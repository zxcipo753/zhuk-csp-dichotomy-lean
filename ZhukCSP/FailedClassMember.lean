import ZhukCSP.SurvivingClassFamily
import ZhukCSP.SurvivingCoverSequence

namespace ZhukCSP.Simplified

def ConnectedLinear [Fintype A] (N : J → Table V A) (S : StrategyStage V A m) : Prop :=
  ∃ H : RectangularIncidences N S.domains S.op, ConnectedIncidences H ∧ SolutionsSubdirect N S.domains ∧
    ∀ r i, LinearEquality (factorOfCongruence (domainAlg S.special ((N r).scope i)) (H.con r ((N r).scope i))).target

variable {J V A I : Type} [Fintype J] [Fintype V] [Fintype A] [Finite I] {N : J → Table V A}
    {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)]

namespace DividingClassProblem

/-- Theorem 41, Case 2, Subcase 1. A selected member failing (1b)
produces the linked marked alternative at the *original* parent. -/
theorem failed_member (P : DividingClassProblem N S) (F : I → ScopedSelection N S.domains S.op) (i : I)
    (empty : ¬ ∃ q ∈ P.classes, ∀ j, ∃ x ∈ P.box q, x ∈ tableSolutions (F j).core S.domains)
    (privateClass : ∃ q ∈ P.classes, CrucialRows (F i).core S.domains S.op (P.box q) ∧
      ∀ j, j ≠ i → ∃ x ∈ P.box q, x ∈ tableSolutions (F j).core S.domains)
    (ih : ∀ q ∈ P.classes, CrucialRows (F i).core S.domains S.op (P.box q) →
      CrucialCoverAlternative (F i).core S (domainFiber S.domains (P.bottom q)))
    (fails : ¬ ConnectedLinear (F i).core S) : CrucialCoverAlternative N S (fun v => (P.B v).elts) := by
  classical
  let K (j : I) := (F j).coreCover P.distinct P.ambient
  let aux : {j : I // j ≠ i} ⊕ (F i).Index → CompatibleCover N S
    | .inl j => K j.val
    | .inr r => (K i).enlargeRow r
  let _ := (F i).finite
  let _ : Fintype P.Q := Fintype.ofFinite _
  let ok := {q | ∀ j, Synchronized.bottomFeasible (aux j) (P.bottom q)}
  obtain ⟨q,hq,bad,priv⟩ := privateClass
  have any : Nonempty (F i).Index := by
    by_contra! no
    obtain ⟨x,bx⟩ := P.box_live hq
    exact bad.1 ⟨x,bx,fun k => (no.false k).elim⟩
  have live (q) (h : q ∈ ok) : q ∈ P.classes := by
    obtain ⟨r⟩ := any
    obtain ⟨x,inside,_⟩ := h (.inr r)
    exact ⟨x P.z,inside P.z⟩
  have introX (q) {x : V → A} (d : ∀ v, (v,x v) ∈ P.bottom q) (v : V) : (v,x v) ∈ S.domains :=
    (Finset.filter_subset ..) ((Synchronized.mem_anchorBox P.z P.key _ _).mp ((enforce_spec N _).1 (d v))).1
  apply descend_marked_covers aux P.z P.key (P.sigma.quotAlg.op ()) P.anchor_hom P.closed P.B
  · refine ⟨q,?_⟩
    rintro (j | r)
    · obtain ⟨x,bx,sx⟩ := priv j.val j.property; exact ⟨x.values,bx,sx⟩
    · obtain ⟨x,bx,rest,hw⟩ := bad.2 r
      exact ⟨x.values,bx,((K i).enlarged_solution r x).mpr ⟨rest,hw⟩⟩
  · exact live
  · intro b hb
    have h : b ∈ ok := hb
    have others (j) (ne : j ≠ i) : ∃ x ∈ P.box b, x ∈ tableSolutions (F j).core S.domains := by
      obtain ⟨y,dom,sol⟩ := h (.inl ⟨j,ne⟩)
      exact ⟨fun v => ⟨y v,introX b dom v⟩,dom,sol⟩
    have crucial : CrucialRows (F i).core S.domains S.op (P.box b) := by
      refine ⟨fun s => empty ⟨b,live b h,fun j => (Classical.em (j=i)).elim (fun e => e ▸ s) (others j)⟩,?_⟩
      intro r
      obtain ⟨y,dom,sol⟩ := h (.inr r)
      let x : DomainAssignment S.domains := fun v => ⟨y v,introX b dom v⟩
      exact ⟨x,dom,((K i).enlarged_solution r x).mp sol⟩
    cases ih b (live b h) crucial with
    | connected H conn sd linear => exact (fails ⟨H,conn,sd,linear⟩).elim
    | covered G Ω normal H conn lk miss cr =>
      let W : CompatibleCover N S := (K i).follow G
      let M : MarkedCover N S := ⟨W,Ω,normal,H,conn,lk,miss⟩
      exact ⟨M,cr⟩

end DividingClassProblem
end ZhukCSP.Simplified
