import ZhukCSP.DividingClassForest
import ZhukCSP.LastClassOccurrence

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V A J : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A} (P : DividingClassProblem N S)
    (F : ScopedSelection N S.domains S.op)

theorem in_top {q : P.Q} {G : CompatibleCover N S} (x : DomainAssignment G.domains) :
    (∀ v, (G.map.parent v,(x v).val) ∈ P.top q) ↔ P.inParent G x ∧ ∀ v, P.pinned G q x v := by
  have e v := (Synchronized.mem_anchorBox (D := P.parent) (q := q) P.z P.key (G.map.parent v) (x v).val).trans
    (and_congr_left' (mem_boxDomains (G.map.domainEquiv v (x v))))
  exact ⟨fun h => ⟨fun v => ((e v).mp (h v)).1,fun v => ((e v).mp (h v)).2⟩,
    fun ⟨b,p⟩ v => (e v).mpr ⟨b v,p v⟩⟩

theorem forest_core_weak {q : P.Q} (cr : CrucialRows F.core S.domains S.op (P.box q)) (k : F.Index) :
    let G := P.forest F
    ∃ x : DomainAssignment G.domains, P.inParent G x ∧ (∀ j, P.pinned G q x j) ∧
      (∀ r, r ≠ .inl k → (G.child r).Satisfied x.values) ∧ ((G.child (.inl k)).cover G.map.stage.op).Satisfied x.values := by
  classical
  intro G
  let K := P.member F
  obtain ⟨y,dy,rest,weak⟩ := cr.2 k
  choose w valid rt using fun v => ((P.trees v).holds_iff_realizes _).mp ((P.tree_test v q _).mpr (dy v))
  let s : G.Vars → A := fun p => w p.1 p.2
  have mem (u : G.Vars) : (G.map.parent u,s u) ∈ P.top q := SupportTree.mem_of_realizes (valid u.1) u.2
  have le : P.top q ⊆ S.domains := fun ⟨v,b⟩ h => (Finset.filter_subset ..) ((Synchronized.mem_anchorBox P.z P.key _ _).mp h).1
  let x : DomainAssignment G.domains := fun v => ⟨s v,(G.map.domain _ _).mpr (le (mem v))⟩
  have root : s ∘ K.forestRoot P.trees = y.values := funext rt
  have box := (P.in_top x).mp mem
  refine ⟨x,box.1,box.2,?_,?_⟩
  · rintro (j | ⟨v,r⟩) ne
    · change (F.core j).Satisfied (s ∘ K.forestRoot P.trees)
      exact root.symm ▸ rest j (fun e => ne (congrArg Sum.inl e))
    · exact (K.branch_solution _ _ v _ le _ (SupportTree.mem_of_realizes (valid v))).mpr (valid v) r
  · apply ((F.core k).cover_on_root_copy (K.forestRoot P.trees) (K.forestRoot_domain P.trees) (K.forestRoot_op P.trees) x).mpr
    exact root.symm ▸ weak

/-- The trees rooted at unused core variables can be pinned first. Their
root values are free to change, so the restrictions leave every core row
satisfied. This forces a last pin above an occurring core variable. -/
theorem pin_unused_roots {q : P.Q} (hq : q ∈ P.classes)
    (feasible : ∃ x ∈ tableSolutions F.core S.domains, ∀ v, x v ∈ (P.B v).elts) :
    let G := P.forest F
    ∃ x ∈ tableSolutions G.child G.domains, P.inParent G x ∧
      ∀ v : G.Vars, ¬ Occurs F.core v.1 → P.pinned G q x v := by
  classical
  intro G
  obtain ⟨old,sol,bo⟩ := feasible
  obtain ⟨y,by'⟩ := P.box_live hq
  let D v := if Occurs F.core v then P.parent else P.top q
  let a v := if Occurs F.core v then (old v).val else (y v).val
  have tests v : (P.trees v).Holds (D v) (a v) := by
    by_cases h : Occurs F.core v
    · simpa only [D,a,ite_eq_left h] using (P.trees v).supported (Finset.Subset.refl _) P.one ((mem_boxDomains _).mpr (bo v))
    · simpa only [D,a,ite_eq_right h] using (P.tree_test v q _).mpr (by' v)
  choose t vt rt using fun v => ((P.trees v).holds_iff_realizes _).mp (tests v)
  have sub v : D v ⊆ P.parent := by
    by_cases h : Occurs F.core v
    · exact (ite_eq_left h : D v = P.parent).symm ▸ Finset.Subset.refl _
    · rw [show D v = P.top q from ite_eq_right h]
      exact fun ⟨u,b⟩ h => ((Synchronized.mem_anchorBox P.z P.key u b).mp h).1
  let x : DomainAssignment G.domains := fun v => ⟨t v.1 v.2,(G.map.domain _ _).mpr
    ((Finset.filter_subset ..) (sub v.1 (SupportTree.mem_of_realizes (vt v.1) v.2)))⟩
  refine ⟨x,?_,fun v => (mem_boxDomains (G.map.domainEquiv v (x v))).mp (sub v.1 (SupportTree.mem_of_realizes (vt v.1) v.2)),?_⟩
  · rintro (k | ⟨v,r⟩)
    · apply (congrArg (· ∈ (F.core k).rows) (show x.values ∘ (G.child (.inl k)).scope = old.values ∘ (F.core k).scope from ?_)).mpr (sol k)
      funext j; exact (rt _).trans (ite_eq_left (show Occurs F.core ((F.core k).scope j) from ⟨k,j,rfl⟩))
    · exact ((P.member F).branch_solution _ _ v _ ((sub v).trans (Finset.filter_subset ..)) _ (SupportTree.mem_of_realizes (vt v))).mpr (vt v) r
  · intro v h
    exact ((Synchronized.mem_anchorBox P.z P.key _ _).mp
      ((show D v.1 = P.top q from ite_eq_right h) ▸ SupportTree.mem_of_realizes (vt v.1) v.2)).2

end ZhukCSP.Simplified.DividingClassProblem
