import ZhukCSP.ScopedForestCover
import ZhukCSP.ClassMemberIncidences

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V A J : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A} (P : DividingClassProblem N S)
    (F : ScopedSelection N S.domains S.op)

noncomputable abbrev top (q : P.Q) := Synchronized.anchorBox P.parent P.z P.key q
noncomputable def trees (v : V) : SupportTree N v := by
  classical let _ : Fintype P.Q := Fintype.ofFinite _; exact (uniform_class_tree N P.top v).choose

theorem tree_test (v : V) (q : P.Q) (a) : (P.trees v).Holds (P.top q) a ↔ (v,a) ∈ P.bottom q := by
  classical let _ : Fintype P.Q := Fintype.ofFinite _; exact (uniform_class_tree N P.top v).choose_spec q a

noncomputable abbrev member := F.coreCover P.distinct P.ambient
noncomputable abbrev forest := (P.member F).localForest P.trees P.closed

theorem forest_normal : ∀ r, Function.Injective ((P.forest F).child r).scope :=
  (P.member F).local_normal _ _ (fun k => (F.table k).essential_scope_injective _ (P.distinct (F.origin k)))

noncomputable def rootCopy : VariableCopy S.domains (P.forest F).domains S.op (P.forest F).map.stage.op where
  var := ⟨(P.member F).forestRoot P.trees,fun _ _ e => congrArg Sigma.fst e⟩
  dom := (P.member F).forestRoot_domain _
  operation := (P.member F).forestRoot_op _

theorem forest_sd (sd : SolutionsSubdirect F.core S.domains) : SolutionsSubdirect (P.forest F).child (P.forest F).domains := by
  intro v a ha
  obtain ⟨s,ss,atv⟩ := (P.member F).forest_subdirect P.trees P.cycle.1 sd v a ha
  exact ⟨s,((P.member F).local_solution _ _ _ (Finset.Subset.refl _) s).mpr ss,atv⟩

/-- Every pair inside a single tree has a parent walk whose value pairs
extend in the unrestricted forest, including all core constraints. -/
theorem branch_path (sd : SolutionsSubdirect F.core S.domains) (u v : (P.forest F).Vars)
    (same : u.1=v.1) :
    ∃ p : Walk N ((P.forest F).map.parent u) ((P.forest F).map.parent v),
      ∀ a b, p.Connects S.domains a b → ∃ s, NetworkSolution (P.forest F).child (P.forest F).domains s ∧ s u=a ∧ s v=b := by
  obtain ⟨h,i⟩ := u; obtain ⟨j,k⟩ := v; change h=j at same; subst j
  let K := P.member F
  obtain ⟨p,ext⟩ := K.forest_diagonal_tracks_path P.trees P.cycle.1 sd h i k
    (fun a b => ∃ s, NetworkSolution (P.forest F).child (P.forest F).domains s ∧
      s ⟨h,i⟩=a ∧ s ⟨h,k⟩=b) (fun s ss => ⟨s,(K.local_solution _ _ _ (Finset.Subset.refl _) s).mpr ss,rfl,rfl⟩)
  exact ⟨p,ext⟩

theorem forest_to_bottom (q : P.Q) (s : (P.forest F).Vars → A)
    (dom : ∀ v, ((P.forest F).map.parent v,s v) ∈ P.top q)
    (sol : ∀ r, ((P.forest F).child r).Satisfied s) :
    ∃ x ∈ P.box q, x ∈ tableSolutions F.core S.domains := by
  classical
  let K := P.member F
  have le : P.top q ⊆ S.domains := fun ⟨v,a⟩ h =>
    (Finset.filter_subset ..) ((Synchronized.mem_anchorBox P.z P.key _ _).mp h).1
  have real := (K.forest_solution P.trees (P.top q) s).mp
    ((K.local_solution P.trees P.closed _ le s).mp ⟨fun v => (K.mem_forestDomains _ _ _).mpr (dom v),sol⟩)
  let y (v) := s (K.forestRoot P.trees v)
  have inside (v) : (v,y v) ∈ P.bottom q :=
    (P.tree_test v q _).mp (((P.trees v).holds_iff_realizes _).mpr ⟨_,real.1 v,rfl⟩)
  exact ⟨fun v => ⟨y v,le ((enforce_spec N _).1 (inside v))⟩,inside,real.2⟩

end ZhukCSP.Simplified.DividingClassProblem
