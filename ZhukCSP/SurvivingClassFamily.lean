import ZhukCSP.ClassWeakeningNetworks
import ZhukCSP.StructuralCoverInduction

namespace ZhukCSP.Simplified

variable {J V A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)]

/-- Data of the surviving-class case, after removing empty nullary tables. -/
structure DividingClassProblem (N : J → Table V A) (S : StrategyStage V A m)
    [∀ v, Nonempty (DomainAt S.domains v)] where
  B : ∀ v, Subalg (domainAlg S.special v)
  distinct : ∀ r, Function.Injective (N r).scope
  essential : ∀ r i, (N r).essentialColumn S.domains i
  closed : ∀ r, (N r).CompatibleOn S.domains S.op
  cycle : CycleConsistent N S.domains
  irreducible : Irreducible N S.domains
  inhabited : ∀ r, ∃ t, (N r).Valid S.domains t
  root : ∀ v, Strong (B v) (Subalg.full _)
  free : ∀ v, BACFree (B v).alg
  one : OneConsistent N (boxDomains S.domains (fun v => (B v).elts))
  crucial : CrucialRows N S.domains S.op {x | ∀ v, x v ∈ (B v).elts}
  cuts : ∀ r L, cornerExtension L ((N r).typedRows S.domains) = (N r).typedRows S.domains
  z : V
  pin : Subalg (domainAlg S.special z)
  kind : DividingType
  sigma : Congruence (singleAlg (S.op z))
  type_ok : kind = .linear ∨ kind = .pc
  divides : StepAt (.factor kind) sigma pin (B z)
  survives : survivingClass N S B z sigma
  below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))

namespace DividingClassProblem

variable {N : J → Table V A} (P : DividingClassProblem N S)

abbrev Q := Quotient P.sigma.toSetoid
noncomputable abbrev key := anchorCode S P.z P.sigma
noncomputable abbrev parent := boxDomains S.domains (fun v => (P.B v).elts)
noncomputable def bottom (q : P.Q) : Domains V A := by
  classical exact enforce N (Synchronized.anchorBox P.parent P.z P.key q)
def box (q : P.Q) : Set (DomainAssignment S.domains) := {x | ∀ v, (v,(x v).val) ∈ P.bottom q}
def classes : Set P.Q := {q | ∃ a, (P.z,a) ∈ P.bottom q}

theorem anchor_hom : AlgHom (singleAlg (S.op P.z)) P.sigma.quotAlg (fun a => P.key a.val) := by
  have eqn (x : DomainAt S.domains P.z) : P.key x.val = Quotient.mk P.sigma.toSetoid x := by
    classical unfold key anchorCode; rw [dite_eq_left x.property]
  rintro ⟨⟩ xs; simpa only [eqn] using quotient_hom P.sigma () xs

include P in
theorem ambient (v : V) : ∃ a, (v,a) ∈ S.domains := by
  obtain ⟨a,_⟩ := (P.B v).live; exact ⟨a.val,a.property⟩

theorem box_live {q} (hq : q ∈ P.classes) : (P.box q).Nonempty := by
  classical
  have live (v) : ∃ a, (v,a) ∈ P.parent := by
    obtain ⟨b,bb⟩ := (P.B v).live; exact ⟨b.val,(mem_boxDomains b).mpr bb⟩
  choose a ha using live_pruned_class P.one live (crucial_unfragmented P.crucial) P.z P.key q hq
  exact ⟨fun v => ⟨a v,(Finset.filter_subset ..) ((Synchronized.mem_anchorBox P.z P.key _ _).mp
    ((enforce_spec N _).1 (ha v))).1⟩,ha⟩

/-- A literal essential-scope family with no common class, private
one-row witnesses, and an applicable induction call at every crucial class. -/
theorem family :
    ∃ (I : Set (Set P.Q)) (F : I → ScopedSelection N S.domains S.op), I.Nonempty ∧
      (¬ ∃ q ∈ P.classes, ∀ i, ∃ x ∈ P.box q, x ∈ tableSolutions (F i).core S.domains) ∧
      (∀ i, ∃ q ∈ P.classes, CrucialRows (F i).core S.domains S.op (P.box q) ∧
        ∀ j, j ≠ i → ∃ x ∈ P.box q, x ∈ tableSolutions (F j).core S.domains) ∧
      ∀ i q, q ∈ P.classes → CrucialRows (F i).core S.domains S.op (P.box q) →
        CrucialCoverAlternative (F i).core S (domainFiber S.domains (P.bottom q)) := by
  classical
  have ne : P.classes.Nonempty := by
    have h := P.survives
    unfold survivingClass at h
    simp only at h
    rw [show Fintype.ofFinite J = (inferInstance : Fintype J) from Subsingleton.elim ..] at h
    exact h
  obtain ⟨I,F,hit,absent,priv⟩ := scoped_class_family P.distinct P.ambient P.closed P.box P.classes ne
    (fun q _ ⟨x,bx,sol⟩ => P.crucial.1 ⟨x,fun v => (mem_boxDomains (x v)).mp
      ((Synchronized.mem_anchorBox P.z P.key _ _).mp ((enforce_spec N _).1 (bx v))).1,sol⟩)
  have sat (i : I) (q) : (∃ x ∈ P.box q, x ∈ tableSolutions (F i).core S.domains) ↔
      ∃ x ∈ P.box q, x ∈ tableSolutions (F i).table S.domains :=
    exists_congr (fun x => and_congr_right' ((F i).core_solution P.distinct x))
  refine ⟨I,F,hit,fun ⟨q,h,all⟩ => absent ⟨q,h,fun j => (sat j q).mp (all j)⟩,?_,?_⟩
  · intro i; obtain ⟨q,h,cr,other⟩ := priv i
    exact ⟨q,h,crucial_essential_rows (net := (F i).table) (fun k => P.distinct ((F i).origin k)) P.ambient cr,
      fun j ne => (sat j q).mpr (other j ne)⟩
  · intro i q; exact ranked_class_member P.distinct P.closed P.cycle P.irreducible P.inhabited
      (crucial_unfragmented P.crucial) P.B P.root P.one P.divides q (F i) P.below

end DividingClassProblem
end ZhukCSP.Simplified
