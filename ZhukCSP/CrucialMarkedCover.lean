import ZhukCSP.MarkedCrucialRows
import ZhukCSP.MarkedComponentReindex
import ZhukCSP.UniformCoverScopes
import ZhukCSP.CoveredPCClassBoxes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- The end of Case 2, Subcase 1 of Theorem 41. The whole assembly can
be made crucial while retaining the given linked subinstance with its
actual tables. Unmarked auxiliary rows may have repeated columns. -/
theorem crucialize_marked_cover (F : CompatibleCover net S) {U : ∀ v, Set (DomainAt S.domains v)}
    (C : Set F.Rows) (normal : ∀ r ∈ C, Function.Injective (F.child r).scope)
    (P : RectangularIncidences (fun r : C => F.child r.val) F.domains F.map.stage.op)
    (conn : ConnectedIncidences P) (linked : InstanceLinked (fun r : C => F.child r.val) F.domains)
    (miss : ¬ SolutionsSubdirect (fun r : C => F.child r.val) F.domains)
    (live : {x : DomainAssignment F.domains | ∀ v, F.map.domainEquiv v (x v) ∈ U (F.map.parent v)}.Nonempty)
    (absent : ¬ ∃ x ∈ tableSolutions F.child F.domains, ∀ v, F.map.domainEquiv v (x v) ∈ U (F.map.parent v))
    (weak : ∀ r ∈ C, ∃ x : DomainAssignment F.domains, (∀ v, F.map.domainEquiv v (x v) ∈ U (F.map.parent v)) ∧
      (∀ j, j ≠ r → (F.child j).Satisfied x.values) ∧ ((F.child r).cover F.map.stage.op).Satisfied x.values) :
    CrucialCoverAlternative net S U := by
  classical
  let _ := F.finiteVars; let _ := Fintype.ofFinite F.Vars
  let box := {x : DomainAssignment F.domains | ∀ v, F.map.domainEquiv v (x v) ∈ U (F.map.parent v)}
  let N (r : F.Rows) := if r ∈ C then F.child r else (F.child r).uniqueTable F.domains
  have norm r : Function.Injective (N r).scope := by
    by_cases h : r ∈ C
    · rw [show N r = F.child r from ite_eq_left h]; exact normal r h
    · rw [show N r = _ from ite_eq_right h]; exact (F.child r).unique_injective F.domains
  have cl r : (N r).CompatibleOn F.domains F.map.stage.op := by
    by_cases h : r ∈ C
    · simpa only [N,ite_eq_left h] using F.closed r
    · simpa only [N,ite_eq_right h] using (F.child r).unique_closed (F.closed r)
  have sat (r) (x : DomainAssignment F.domains) : (N r).Satisfied x.values ↔ (F.child r).Satisfied x.values := by
    by_cases h : r ∈ C
    · rw [show N r = F.child r from ite_eq_left h]
    · rw [show N r = _ from ite_eq_right h]
      exact (F.child r).unique_solution _ x.values (fun v => (x v).property)
  let G : ExpandedCover F.child F.domains N F.domains := {
    parent := id
    domain := fun _ _ => Iff.rfl
    row := fun r => by
      by_cases h : r ∈ C
      · rw [show N r = F.child r from ite_eq_left h]
        exact .weak r id (fun _ => rfl) (fun _ _ e => e) (fun _ h => h)
      · rw [show N r = _ from ite_eq_right h]
        exact .weak r (F.child r).namePort (fun j => ((F.child r).name_at j).symm) (fun _ _ e => e)
          (fun t ht => (Table.valid_projectOn _ _ _ _ (fun j => ((F.child r).name_at j).symm) _).mpr ⟨t,ht,rfl⟩) }
  obtain ⟨T,crucial⟩ := select_scoped_crucial norm cl (box := box) live
    (fun ⟨x,bx,sx⟩ => absent ⟨x,fun r => (sat r _).mp (sx r),bx⟩)
  obtain ⟨embed,keep⟩ := T.retains_marked crucial C (fun r hr => by
    obtain ⟨x,bx,rest,all⟩ := weak r hr
    exact ⟨x,bx,fun j ne => (sat j _).mpr (rest j ne),(show N r = F.child r from ite_eq_left hr).symm ▸ all⟩)
  let W : CompatibleCover net S := ⟨F.Vars,T.Index,F.finiteVars,T.finite,T.literal,F.domains,
    F.map.comp (G.comp T.literalCover),fun k => T.literal_closed cl k⟩
  let Ω := Set.range embed
  let e : Ω ≃ C := (Equiv.ofInjective embed embed.injective).symm
  have row (r : Ω) : W.child r.val = F.child (e r).val := by
    have eqn : embed (e r) = r.val := congrArg Subtype.val (e.symm_apply_apply r)
    exact eqn ▸ (keep (e r)).trans (ite_eq_left (e r).property)
  have eqn : (fun r : Ω => W.child r.val) = (fun r : C => F.child r.val) ∘ e := funext row
  have data : ∃ R : RectangularIncidences (fun r : Ω => W.child r.val) F.domains F.map.stage.op,
      ConnectedIncidences R ∧ InstanceLinked (fun r : Ω => W.child r.val) F.domains ∧
      ¬ SolutionsSubdirect (fun r : Ω => W.child r.val) F.domains := by
    rw [eqn]; exact reindex_marked_component e P conn linked miss
  obtain ⟨R,rc,lk,bad⟩ := data
  refine .covered W Ω (fun r hr => (row ⟨r,hr⟩).symm ▸ normal _ (e ⟨r,hr⟩).property)
    R rc lk bad (T.literal_crucial crucial)

end ZhukCSP.Simplified
