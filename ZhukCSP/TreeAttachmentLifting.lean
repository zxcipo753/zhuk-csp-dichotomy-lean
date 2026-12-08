import ZhukCSP.TreeAugmentedCover
import ZhukCSP.TreeAlgebra

namespace ZhukCSP.Simplified.CompatibleCover

variable {J V A : Type} [Fintype A] {net : J → Table V A} {S : StrategyStage V A m}
    (F : CompatibleCover net S) (tree : ∀ v, SupportTree net v)

/-- Root assignments extend exactly when each of their values passes its
individual tree test. Each auxiliary occurrence satisfies its own box. -/
theorem forest_extension (D : Domains V A) (y : F.Vars → A) :
    (∀ v, (tree (F.map.parent v)).Holds D (y v)) ↔
      ∃ s : F.ForestVar tree → A, s ∘ F.forestRoot tree = y ∧
        (∀ p, (p,s p) ∈ F.forestDomains tree D) ∧
        ∀ v, ∀ a ∈ F.forestAtoms tree v, a.table.Satisfied s := by
  constructor
  · intro holds
    choose w real root using fun v => ((tree _).holds_iff_realizes _).mp (holds v)
    let s (p : F.ForestVar tree) := w p.1 p.2
    have mem (p : F.ForestVar tree) := SupportTree.mem_of_realizes (real p.1) p.2
    refine ⟨s,funext root,fun p => (F.mem_forestDomains tree _ _).mpr (mem p),fun v a ha => ?_⟩
    exact (a.satisfied s).mpr ((F.forestAtoms_spec tree v D s (fun p => mem ⟨v,p⟩)).mp (real v) a ha)
  · rintro ⟨s,rfl,dom,rows⟩ v
    refine ((tree _).holds_iff_realizes _).mpr ⟨fun p => s ⟨v,p⟩,?_,rfl⟩
    exact (F.forestAtoms_spec tree v D s (fun p => (F.mem_forestDomains tree _ _).mp (dom ⟨v,p⟩))).mpr
      (fun a ha => (a.satisfied _).mp (rows v a ha))

theorem forest_solution (D : Domains V A) (s : F.ForestVar tree → A) :
    NetworkSolution (F.forestTable tree) (F.forestDomains tree D) s ↔
      (∀ x, (tree (F.map.parent x)).Realizes D (fun p => s ⟨x,p⟩)) ∧
      ∀ r, (F.child r).Satisfied (s ∘ F.forestRoot tree) := by
  constructor
  · rintro ⟨dom,rows⟩
    exact ⟨fun x => (F.forestAtoms_spec tree x D s (fun p => (F.mem_forestDomains tree _ _).mp (dom ⟨x,p⟩))).mpr
      (fun a ha => (a.satisfied _).mp (rows (.inr ⟨x,a,ha⟩))),fun r => rows (.inl r)⟩
  · rintro ⟨real,head⟩
    have mem (p : F.ForestVar tree) := SupportTree.mem_of_realizes (real p.1) p.2
    refine ⟨fun p => (F.mem_forestDomains tree _ _).mpr (mem p),?_⟩
    rintro (r | ⟨v,a⟩)
    · exact head r
    · exact (a.val.satisfied _).mpr ((F.forestAtoms_spec tree v D s (fun p => mem ⟨v,p⟩)).mp (real v) a.val a.property)

/-- Lift a witness for the all-weaker relation of a particular core row
through the attachment. Every other old or auxiliary row stays satisfied. -/
theorem forest_weakened_solution {D : Domains V A} (le : D ⊆ S.domains) (r : F.Rows)
    (y : DomainAssignment F.domains) (tests : ∀ v, (tree (F.map.parent v)).Holds D (y v).val)
    (others : ∀ j, j ≠ r → (F.child j).Satisfied y.values)
    (weak : ((F.child r).cover F.map.stage.op).Satisfied y.values) :
    ∃ s, (∀ v, (v,s v) ∈ F.forestDomains tree D) ∧
      (∀ j, j ≠ Sum.inl r → (F.forestTable tree j).Satisfied s) ∧
      ((F.forestTable tree (.inl r)).cover (F.forestMap tree).stage.op).Satisfied s := by
  obtain ⟨s,root,dom,rows⟩ := (F.forest_extension tree D y.values).mp tests
  let x : DomainAssignment (F.forestDomains tree S.domains) := fun p =>
    ⟨s p,(F.mem_forestDomains tree _ _).mpr (le ((F.mem_forestDomains tree _ _).mp (dom p)))⟩
  refine ⟨s,dom,?_,?_⟩
  · rintro (j | ⟨v,a⟩) ne
    · change (F.child j).Satisfied (s ∘ F.forestRoot tree)
      exact root.symm ▸ others j (fun e => ne (congrArg Sum.inl e))
    · exact rows v _ a.property
  · apply ((F.child r).cover_on_root_copy (F.forestRoot tree) (F.forestRoot_domain tree) (F.forestRoot_op tree) x).mpr
    exact root.symm ▸ weak

/-- A tree attached at just one root preserves subdirectness even at the
new internal occurrences. -/
theorem forest_subdirect (one : OneConsistent net S.domains) (sd : SolutionsSubdirect F.child F.domains) :
    SolutionsSubdirect (F.forestTable tree) (F.forestDomains tree S.domains) := by
  classical
  rintro ⟨v,p⟩ a ha
  have raw := (F.mem_forestDomains tree _ _).mp ha
  obtain ⟨w,atp⟩ := (tree (F.map.parent v)).coord_onto one p rfl ⟨a,raw⟩
  let b := SupportTree.coord (tree (F.map.parent v)).root (tree _).label_root w
  obtain ⟨y,sy,ey⟩ := sd v b.val ((F.map.domain _ _).mpr b.property)
  have test (j) := (tree (F.map.parent j)).supported (Finset.Subset.refl _) one ((F.map.domain _ _).mp (sy.1 j))
  choose ts valid root using fun j => ((tree _).holds_iff_realizes _).mp (test j)
  let parts (j : F.Vars) : (tree (F.map.parent j)).Pos → A :=
    if h : j=v then h.symm ▸ (fun p => (w.val p).val) else ts j
  have here : parts v = fun p => (w.val p).val := by simp [parts]
  have roots (j) : parts j (tree (F.map.parent j)).root = y j := by
    by_cases e : j=v
    · subst j; rw [here]; exact ey.symm
    · simpa [parts,e] using root j
  let s (p : F.ForestVar tree) := parts p.1 p.2
  refine ⟨s,(F.forest_solution tree _ s).mpr ⟨fun j => ?_,fun r => ?_⟩, (congrFun here p).trans (congrArg Subtype.val atp)⟩
  · by_cases e : j=v
    · subst j; exact (congrArg ((tree (F.map.parent v)).Realizes S.domains) here).mpr w.property
    · simpa only [s,parts,dite_eq_right e] using valid j
  · exact (show s ∘ F.forestRoot tree = y from funext roots).symm ▸ sy.2 r

end ZhukCSP.Simplified.CompatibleCover
