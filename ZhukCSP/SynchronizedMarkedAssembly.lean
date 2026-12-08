import ZhukCSP.EmbeddedMarkedComponent
import ZhukCSP.PrunedClassSpectra

namespace ZhukCSP.Simplified.Synchronized

variable {I J V A Q : Type} [Finite I] [Fintype A] [Fintype J] [Fintype Q]
    [DecidableEq V] [DecidableEq A] {S : StrategyStage V A m} {N : J → Table V A}

def bottomFeasible (F : CompatibleCover N S) (E : Domains V A) : Prop :=
  ∃ x : F.Vars → A, (∀ v, (F.map.parent v,x v) ∈ E) ∧ ∀ r, (F.child r).Satisfied x

/-- Assemble the marked final member, the earlier covers, and the other
weakenings. A private surviving class supplies witnesses for every marked
row in the whole synchronized instance. -/
theorem assemble_marked (K : I → CompatibleCover N S) (z : V) (key : A → Q)
    (op : Op Q (m+2)) (hom : AlgHom (singleAlg (S.op z)) (singleAlg op) (fun a => key a.val))
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (B : ∀ v, Subalg (domainAlg S.special v))
    (i : I) (Ω : Set (K i).Rows) (di : ∀ r ∈ Ω, Function.Injective ((K i).child r).scope)
    (H : RectangularIncidences (fun r : Ω => (K i).child r.val) (K i).domains (K i).map.stage.op)
    (conn : ConnectedIncidences H) (lk : InstanceLinked (fun r : Ω => (K i).child r.val) (K i).domains)
    (miss : ¬ SolutionsSubdirect (fun r : Ω => (K i).child r.val) (K i).domains) :
    let D := boxDomains S.domains (fun v => (B v).elts)
    let E := fun q => enforce N (anchorBox D z key q)
    (¬ ∃ a, (z,a) ∈ D ∧ ∀ j, bottomFeasible (K j) (E (key a))) →
    ∀ a, (z,a) ∈ D → (∀ j, j ≠ i → bottomFeasible (K j) (E (key a))) →
    (∀ r ∈ Ω, ∃ x : DomainAssignment (K i).domains, (∀ v, ((K i).map.parent v,(x v).val) ∈ E (key a)) ∧
      (∀ s, s ≠ r → ((K i).child s).Satisfied x.values) ∧ (((K i).child r).cover (K i).map.stage.op).Satisfied x.values) →
    CrucialCoverAlternative N S (fun v => (B v).elts) := by
  classical
  intro D E absent a atZ prev weak
  choose tree test using fun v => uniform_class_tree N (anchorBox D z key) v
  let L := fun j => (K j).attachTrees tree cl
  let F := cover L z key op hom
  have feasible (j q) := attached_class_iff K z key cl D tree (fun q v => test v q) j q
  let u : VariableCopy (K i).domains F.domains (K i).map.stage.op F.map.stage.op := {
    var := ⟨fun x => port L i ((K i).forestRoot tree x),fun _ _ h => by
      have e := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2
      exact congrArg Sigma.fst e⟩
    dom := fun v b => ((mem_domains L z _ _).trans (((L i).map.domain _ _).symm)).trans ((K i).forestRoot_domain tree v b)
    operation := fun v x => (K i).forestRoot_op tree v (fun j => ⟨(x j).val,
      ((L i).map.domain _ _).mpr ((mem_domains L z _ _).mp (x j).property)⟩) }
  let f : Ω ↪ F.Rows := ⟨fun r => .inl ⟨i,.inl r.val⟩,fun _ _ h => Subtype.ext
    (Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2))⟩
  obtain ⟨norm,R,connected,linked,missing⟩ := u.mark_range (M := F.child) f (fun _ => rfl)
    (fun r => di _ r.property) H conn lk miss
  choose old inside using fun v => (B v).live
  apply crucialize_marked_cover F (Set.range f) norm R connected linked missing
  · exact ⟨fun v => (F.map.domainEquiv v).symm (old _),fun v => inside _⟩
  · rintro ⟨x,sx,bx⟩
    have sol : NetworkSolution (table L z key) (domains L z D) x.values :=
      ⟨fun v => (mem_domains L z _ _).mpr ((mem_boxDomains (F.map.domainEquiv v (x v))).mpr (bx v)),sx⟩
    obtain ⟨b,atB,each⟩ := (solution_iff L z key D).mp ⟨_,sol⟩
    exact absent ⟨b,atB,fun j => (feasible j _).mp (each j)⟩
  · rintro _ ⟨r,rfl⟩
    obtain ⟨y,dy,rest,all⟩ := weak _ r.property
    let top := anchorBox D z key (key a)
    have le (v : V) (b : A) (h : (v,b) ∈ top) := (mem_anchorBox z key _ _).mp h
    have sub : top ⊆ S.domains := fun ⟨v,b⟩ h => (Finset.filter_subset ..) (le v b h).1
    obtain ⟨s,ds,rows,last⟩ := (K i).forest_weakened_solution tree sub r.val y
      (fun v => (test _ _ _).mpr (dy v)) rest all
    have ds' v := le _ _ (((K i).mem_forestDomains tree _ _).mp (ds v))
    let x : DomainAssignment (L i).domains := fun v => ⟨s v,((L i).map.domain _ _).mpr ((Finset.filter_subset ..) (ds' v).1)⟩
    obtain ⟨h,bh,others,hw⟩ := weakened_component L z key D (Finset.filter_subset ..) op hom i (.inl r.val)
      atZ (fun j ne => (feasible j _).mpr (prev j ne)) x (fun v => (ds' v).1) (fun v => (ds' v).2) rows last
    exact ⟨h,fun v => (mem_boxDomains (F.map.domainEquiv v (h v))).mp (bh v),others,hw⟩

end ZhukCSP.Simplified.Synchronized
