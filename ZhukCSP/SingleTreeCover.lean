import ZhukCSP.LiteralSupportTrees
import ZhukCSP.UniformCoverScopes

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A} {z : V}
    (t : SupportTree net z)

noncomputable def occurrenceDomains (D : Domains V A) : Domains t.Pos A := by
  classical
  let _ := Fintype.ofFinite t.Pos
  exact Finset.univ.filter (fun x => (t.label x.1,x.2) ∈ D)

theorem mem_occurrenceDomains {D : Domains V A} (p a) : (p,a) ∈ occurrenceDomains t D ↔ (t.label p,a) ∈ D := by
  classical simp [occurrenceDomains]

noncomputable def occurrenceAtoms := (literal_support_tree t t.label id (fun _ => rfl)).choose

noncomputable def singleTreeCover (cl : ∀ r, (net r).CompatibleOn S.domains S.op) : CompatibleCover net S where
  Vars := t.Pos
  Rows := ↥(occurrenceAtoms t)
  finiteVars := inferInstance
  finiteRows := inferInstance
  child a := a.val.table
  domains := occurrenceDomains t S.domains
  map := TreeAtom.expanded S.domains _ (mem_occurrenceDomains t) Subtype.val
  closed a := a.val.closed (mem_occurrenceDomains t) cl (fun _ _ => rfl)

/-- The single-tree cover has exactly the realizations of the support tree
for every domain restriction, with one variable per actual occurrence. -/
theorem single_tree_solution (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (D : Domains V A) (s : t.Pos → A) :
    NetworkSolution (singleTreeCover t cl).child (occurrenceDomains t D) s ↔ t.Realizes D s := by
  have rows (dom : ∀ p, (t.label p,s p) ∈ D) := (literal_support_tree t t.label id (fun _ => rfl)).choose_spec D s dom
  constructor
  · rintro ⟨dom,valid⟩
    exact (rows (fun p => (mem_occurrenceDomains t _ _).mp (dom p))).mpr
      (fun a ha => (a.satisfied s).mp (valid ⟨a,ha⟩))
  · intro real
    have dom := SupportTree.mem_of_realizes real
    exact ⟨fun p => (mem_occurrenceDomains t _ _).mpr (dom p),fun a => (a.val.satisfied s).mpr ((rows dom).mp real _ a.property)⟩

end ZhukCSP.Simplified
