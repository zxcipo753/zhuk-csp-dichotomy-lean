import ZhukCSP.TreeAttachmentLifting

namespace ZhukCSP.Simplified.CompatibleCover

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (F : CompatibleCover net S) (tree : ∀ v, SupportTree net v)

/-- Fix an entire realization in one attached tree and solve the rest of
the unrestricted forest. Only the distinguished root is shared with the core. -/
theorem extend_prescribed_tree (one : OneConsistent net S.domains) (sd : SolutionsSubdirect F.child F.domains)
    (v : F.Vars) (w : (tree (F.map.parent v)).Pos → A) (valid : (tree (F.map.parent v)).Realizes S.domains w) :
    ∃ s, NetworkSolution (F.forestTable tree) (F.forestDomains tree S.domains) s ∧ ∀ j, s ⟨v,j⟩ = w j := by
  classical
  let b := w (tree (F.map.parent v)).root
  have hb := (tree (F.map.parent v)).label_root ▸ SupportTree.mem_of_realizes valid (tree _).root
  obtain ⟨y,sy,ey⟩ := sd v b ((F.map.domain _ _).mpr hb)
  have test j := (tree (F.map.parent j)).supported (Finset.Subset.refl _) one ((F.map.domain _ _).mp (sy.1 j))
  choose t vt rt using fun j => ((tree _).holds_iff_realizes _).mp (test j)
  let part (j : F.Vars) : (tree (F.map.parent j)).Pos → A := if e : j=v then e.symm ▸ w else t j
  have atv : part v = w := by simp [part]
  have root (j) : part j (tree (F.map.parent j)).root = y j := by
    by_cases e : j=v
    · subst j; rw [atv]; exact ey.symm
    · simpa [part,e] using rt j
  let s (p : F.ForestVar tree) := part p.1 p.2
  refine ⟨s,(F.forest_solution tree _ s).mpr ⟨fun j => ?_,fun r => ?_⟩,fun i => congrFun atv i⟩
  · by_cases e : j=v
    · subst j; exact (congrArg ((tree (F.map.parent v)).Realizes S.domains) atv).mpr valid
    · simpa [s,part,e] using vt j
  · exact (show s ∘ F.forestRoot tree = y from funext root).symm ▸ sy.2 r

/-- For two occurrences in the same attached tree, a diagonal condition
on every solution of any weakening contains a whole walk of the original
network. This applies also when one occurrence is the attachment root. -/
theorem forest_diagonal_tracks_path (one : OneConsistent net S.domains) (sd : SolutionsSubdirect F.child F.domains)
    (v : F.Vars) (i j : (tree (F.map.parent v)).Pos)
    (R : A → A → Prop)
    (diag : ∀ s, NetworkSolution (F.forestTable tree) (F.forestDomains tree S.domains) s → R (s ⟨v,i⟩) (s ⟨v,j⟩)) :
    ∃ p : Walk net ((tree (F.map.parent v)).label i) ((tree (F.map.parent v)).label j),
      ∀ a b, p.Connects S.domains a b → R a b := by
  obtain ⟨p,ext⟩ := (tree (F.map.parent v)).occurrence_pair_extension one i j
  refine ⟨p,fun a b h => ?_⟩
  obtain ⟨w,valid,ea,eb⟩ := ext a b h
  obtain ⟨s,sol,keep⟩ := F.extend_prescribed_tree tree one sd v w valid
  simpa only [keep,ea,eb] using diag s sol

end ZhukCSP.Simplified.CompatibleCover
