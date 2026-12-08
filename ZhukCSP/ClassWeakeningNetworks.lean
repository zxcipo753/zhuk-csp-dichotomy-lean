import ZhukCSP.ScopedClassFamily
import ZhukCSP.PrunedDividingParents
import ZhukCSP.CoverRowEnlargement

namespace ZhukCSP.Simplified

variable {V A J : Type} [Fintype V] [Fintype A] {S : StrategyStage V A m} {N : J → Table V A}

/-- The selected member on its distinct essential scopes. Its row index
still records the particular weakening chosen on the parent scope. -/
noncomputable def ScopedSelection.core (F : ScopedSelection N S.domains S.op) (k : F.Index) :=
  (F.table k).essentialTable S.domains

noncomputable def ScopedSelection.coreCover (F : ScopedSelection N S.domains S.op)
    (distinct : ∀ r, Function.Injective (N r).scope) (alive : ∀ v, ∃ a, (v,a) ∈ S.domains) : CompatibleCover N S where
  Vars := V
  Rows := F.Index
  finiteVars := inferInstance
  finiteRows := F.finite
  child := F.core
  domains := S.domains
  map := F.cover.comp (essential_network_cover F.table S.domains)
  closed k := (F.table k).essential_closed (distinct (F.origin k)) alive (F.compatible k)

omit [Fintype V] in
theorem ScopedSelection.core_solution (F : ScopedSelection N S.domains S.op)
    (distinct : ∀ r, Function.Injective (N r).scope) (x : DomainAssignment S.domains) :
    x ∈ tableSolutions F.core S.domains ↔ x ∈ tableSolutions F.table S.domains :=
  forall_congr' (fun k => (F.table k).essential_rows _ (distinct (F.origin k)) ((F.table k).view x))

/-- A proper dividing class licenses the structural induction for *every*
selected member crucial at that class, including private classes selected
after other covers have been appended. -/
theorem ranked_class_member [Fintype J] [DecidableEq V] [DecidableEq A]
    [∀ v, Nonempty (DomainAt S.domains v)]
    (distinct : ∀ r, Function.Injective (N r).scope) (cl : ∀ r, (N r).CompatibleOn S.domains S.op)
    (cc : CycleConsistent N S.domains) (irr : Irreducible N S.domains)
    (rows : ∀ r, ∃ t, (N r).Valid S.domains t) (nf : ¬ Fragmented N)
    (B : ∀ v, Subalg (domainAlg S.special v)) (root : ∀ v, Strong (B v) (Subalg.full _))
    (one : OneConsistent N (boxDomains S.domains (fun v => (B v).elts)))
    {z t σ} {C : Subalg (domainAlg S.special z)} (edge : StepAt (.factor t) σ C (B z))
    (q : Quotient σ.toSetoid) (F : ScopedSelection N S.domains S.op)
    (below : CrucialStructureBelow S (reductionMass (boxDomains S.domains (fun v => (B v).elts)))) :
    let E := enforce N (Synchronized.anchorBox (boxDomains S.domains (fun v => (B v).elts)) z (anchorCode S z σ) q)
    (∃ a, (z,a) ∈ E) →
    CrucialRows F.core S.domains S.op {x | ∀ v, (v,(x v).val) ∈ E} →
    CrucialCoverAlternative F.core S (domainFiber S.domains E) := by
  classical
  intro E live crucial
  obtain ⟨U,eqn,path,smaller⟩ := pruned_dividing_parents cl cc nf B root one edge q live
  have fibres : (fun v => (U v).elts) = domainFiber S.domains E := funext (fun v => Set.ext
    (fun a => (mem_boxDomains a).symm.trans (congrArg (fun D => (v,a.val) ∈ D) eqn).to_iff))
  have ambient (v) : ∃ a, (v,a) ∈ S.domains := ⟨_,(Classical.choice (inferInstance : Nonempty (DomainAt S.domains v))).property⟩
  let L := F.coreCover distinct ambient
  let _ := F.finite
  have strong v := (path v).trans (root v)
  have red := cover_one_on_same_variables L.map rfl (Finset.filter_subset ..)
    (show OneConsistent N (boxDomains S.domains (fun v => (U v).elts)) from eqn.symm ▸ (enforce_spec N _).2.1)
  have transform := congrArg (fun T : ∀ v, Set (DomainAt S.domains v) =>
    CrucialRows F.core S.domains S.op {x | ∀ v, x v ∈ T v}) fibres
  rw [← fibres]
  exact (below F.core U smaller (fun k => (F.table k).essential_scope_injective _ (distinct (F.origin k)))
    (fun k => (F.table k).essential_columns _ (distinct (F.origin k))) L.closed (L.map.cycleConsistent cc)
    (L.map.irreducible cc irr ambient rows) strong red (transform.mpr crucial)).2

end ZhukCSP.Simplified
