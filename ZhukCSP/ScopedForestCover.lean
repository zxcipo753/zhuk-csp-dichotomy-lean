import ZhukCSP.ForestBridgePaths
import ZhukCSP.SingleTreeCover
import ZhukCSP.EmbeddedIncidences

namespace ZhukCSP.Simplified.CompatibleCover

variable {J V A : Type} [Fintype A] {S : StrategyStage V A m} {N : J → Table V A}
    (K : CompatibleCover N S) (tree : ∀ v, SupportTree N v) (cl : ∀ r, (N r).CompatibleOn S.domains S.op)

noncomputable abbrev branch (y : K.Vars) := (singleTreeCover (tree (K.map.parent y)) cl).uniqueScopes
abbrev LocalRow := K.Rows ⊕ ((y : K.Vars) × (K.branch tree cl y).Rows)

def branchPort (y : K.Vars) (p : (tree (K.map.parent y)).Pos) : K.ForestVar tree := ⟨y,p⟩

theorem branchPort_injective (y : K.Vars) : Function.Injective (K.branchPort tree y) :=
  fun _ _ e => eq_of_heq (Sigma.mk.inj_iff.mp e).2

noncomputable def localTable : K.LocalRow tree cl → Table (K.ForestVar tree) A
  | .inl k => (K.child k).renameOn (K.forestRoot tree)
  | .inr ⟨y,k⟩ => ((K.branch tree cl y).child k).renameOn (K.branchPort tree y)

noncomputable def localForest : CompatibleCover N S where
  Vars := K.ForestVar tree
  Rows := K.LocalRow tree cl
  finiteVars := (K.attachTrees tree cl).finiteVars
  finiteRows := by let _ := K.finiteVars; let _ := K.finiteRows; let _ (y) := (K.branch tree cl y).finiteRows
                   exact inferInstanceAs (Finite (_ ⊕ ((_ : K.Vars) × _)))
  child := K.localTable tree cl
  domains := K.forestDomains tree S.domains
  map := {
    parent := K.forestParent tree
    domain := K.mem_forestDomains tree
    row := fun r => by
      cases r with
      | inl k => exact (K.forestMap tree).row (.inl k)
      | inr p =>
        obtain ⟨y,k⟩ := p
        exact ((K.branch tree cl y).map.row k).relocate (K.branchPort tree y) (fun _ => rfl)
          (K.branchPort_injective tree y)
          (fun _ _ h => (K.mem_forestDomains tree _ _).mpr (((K.branch tree cl y).map.domain _ _).mp h)) }
  closed
    | .inl k => (K.attachTrees tree cl).closed (.inl k)
    | .inr ⟨y,k⟩ => by
      intro x hx
      let b j i := ((K.branch tree cl y).map.domainEquiv (((K.branch tree cl y).child k).scope i)).symm
        ((K.forestMap tree).domainEquiv _ (x j i))
      exact (K.branch tree cl y).closed k b hx

theorem local_normal (norm : ∀ k, Function.Injective (K.child k).scope) :
    ∀ r, Function.Injective ((K.localForest tree cl).child r).scope
  | .inl k => fun _ _ e => norm k (congrArg Sigma.fst e)
  | .inr ⟨y,k⟩ => (K.branchPort_injective tree y).comp
        (((singleTreeCover (tree (K.map.parent y)) cl).child k).unique_injective _)

/-- A normalized row on a single tree only uses positions in that tree.
At any smaller box its predicates still express the original realization. -/
theorem branch_solution (y : K.Vars) (D : Domains V A) (le : D ⊆ S.domains)
    (s : (tree (K.map.parent y)).Pos → A) (dom : ∀ p, ((tree _).label p,s p) ∈ D) :
    (∀ k, ((K.branch tree cl y).child k).Satisfied s) ↔ (tree (K.map.parent y)).Realizes D s := by
  let t := tree (K.map.parent y)
  let T := singleTreeCover t cl
  have alive p := (mem_occurrenceDomains t p _).mpr (le (dom p))
  have sat (k : T.Rows) := (T.child k).unique_solution T.domains s alive
  exact ⟨fun h => (single_tree_solution t cl D s).mp
    ⟨fun p => (mem_occurrenceDomains t _ _).mpr (dom p),fun k => (sat k).mp (h k)⟩,
    fun h k => (sat k).mpr (((single_tree_solution t cl D s).mpr h).2 k)⟩

theorem local_solution (D : Domains V A) (le : D ⊆ S.domains) (s : K.ForestVar tree → A) :
    NetworkSolution (K.localTable tree cl) (K.forestDomains tree D) s ↔
      NetworkSolution (K.forestTable tree) (K.forestDomains tree D) s := by
  rw [K.forest_solution]
  constructor
  · rintro ⟨dom,rows⟩
    exact ⟨fun y => (K.branch_solution tree cl y D le _ (fun p => (K.mem_forestDomains tree _ _).mp (dom ⟨y,p⟩))).mp
      (fun k => rows (.inr ⟨y,k⟩)),fun k => rows (.inl k)⟩
  · rintro ⟨real,heads⟩
    exact ⟨fun ⟨y,p⟩ => (K.mem_forestDomains tree _ _).mpr (SupportTree.mem_of_realizes (real y) p),
      fun r => by
        cases r with
        | inl k => exact heads k
        | inr p => exact (K.branch_solution tree cl p.1 D le _ (SupportTree.mem_of_realizes (real p.1))).mpr (real p.1) p.2⟩

end ZhukCSP.Simplified.CompatibleCover
