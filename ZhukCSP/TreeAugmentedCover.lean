import ZhukCSP.LiteralSupportTrees
import ZhukCSP.CoverRootCopies

namespace ZhukCSP.Simplified.CompatibleCover

variable {J V A : Type} [Fintype A] {net : J → Table V A} {S : StrategyStage V A m}
    (F : CompatibleCover net S) (tree : ∀ v, SupportTree net v)

abbrev ForestVar := (x : F.Vars) × (tree (F.map.parent x)).Pos

def forestParent (p : F.ForestVar tree) := (tree (F.map.parent p.1)).label p.2

def forestRoot (x : F.Vars) : F.ForestVar tree := ⟨x,(tree (F.map.parent x)).root⟩

theorem forestRoot_name (x) : F.forestParent tree (F.forestRoot tree x) = F.map.parent x := (tree _).label_root

noncomputable def forestAtoms (x : F.Vars) : Finset (TreeAtom net (F.forestParent tree)) :=
  (literal_support_tree (tree (F.map.parent x)) (F.forestParent tree) (fun p => (⟨x,p⟩ : F.ForestVar tree)) (fun _ => rfl)).choose

theorem forestAtoms_spec (x) (D : Domains V A) (s : F.ForestVar tree → A)
    (dom : ∀ p, (F.forestParent tree ⟨x,p⟩,s ⟨x,p⟩) ∈ D) :
    (tree (F.map.parent x)).Realizes D (fun p => s ⟨x,p⟩) ↔ ∀ a ∈ F.forestAtoms tree x, a.Holds s :=
  (literal_support_tree (tree (F.map.parent x)) (F.forestParent tree) (fun p => (⟨x,p⟩ : F.ForestVar tree)) (fun _ => rfl)).choose_spec D s dom

abbrev ForestRow := F.Rows ⊕ ((x : F.Vars) × ↥(F.forestAtoms tree x))

noncomputable def forestTable : F.ForestRow tree → Table (F.ForestVar tree) A
  | .inl k => (F.child k).renameOn (F.forestRoot tree)
  | .inr ⟨_,a⟩ => a.val.table

noncomputable def forestDomains (D : Domains V A) : Domains (F.ForestVar tree) A := by
  classical
  let _ : Finite F.Vars := F.finiteVars
  let _ := Fintype.ofFinite (F.ForestVar tree)
  exact Finset.univ.filter (fun p => (F.forestParent tree p.1,p.2) ∈ D)

theorem mem_forestDomains {D : Domains V A} (p a) :
    (p,a) ∈ F.forestDomains tree D ↔ (F.forestParent tree p,a) ∈ D := by classical simp [forestDomains]

theorem forestRoot_domain (x a) : (F.forestRoot tree x,a) ∈ F.forestDomains tree S.domains ↔ (x,a) ∈ F.domains := by
  rw [F.mem_forestDomains,F.forestRoot_name,F.map.domain]

noncomputable def forestMap :
    ExpandedCover net S.domains (F.forestTable tree) (F.forestDomains tree S.domains) where
  parent := F.forestParent tree
  domain := F.mem_forestDomains tree
  row
    | .inl r => (F.map.row r).relocate _ (F.forestRoot_name tree) (fun _ _ e => congrArg Sigma.fst e)
        (fun x a h => (F.forestRoot_domain tree x a).mpr h)
    | .inr ⟨_,a⟩ => a.val.evidence _ _ (F.mem_forestDomains tree)

theorem forestRoot_op (x) (b : Fin (m+2) → DomainAt (F.forestDomains tree S.domains) (F.forestRoot tree x)) :
    ((F.forestMap tree).stage.op (F.forestRoot tree x) b).val =
      (F.map.stage.op x (fun k => ⟨(b k).val,(F.forestRoot_domain tree _ _).mp (b k).property⟩)).val :=
  TreeAtom.op_values_congr S.op (F.forestRoot_name tree x) (fun _ => rfl)

/-- Attach one literal support tree to every variable of the covering.
Distinct roots have disjoint occurrence sets. The original rows remain
identifiable as the left summand of the enlarged row family. -/
noncomputable def attachTrees (cl : ∀ r, (net r).CompatibleOn S.domains S.op) : CompatibleCover net S where
  Vars := F.ForestVar tree
  Rows := F.ForestRow tree
  finiteVars := by let _ := F.finiteVars; exact inferInstanceAs (Finite ((x : F.Vars) × _))
  finiteRows := by let _ := F.finiteVars; let _ := F.finiteRows; exact inferInstanceAs (Finite (_ ⊕ ((_ : F.Vars) × _)))
  child := F.forestTable tree
  domains := F.forestDomains tree S.domains
  map := F.forestMap tree
  closed
    | .inl r => by
      intro a h
      let b (k : Fin (m+2)) (i) : DomainAt F.domains ((F.child r).scope i) :=
        ⟨(a k i).val,(F.forestRoot_domain tree _ _).mp (a k i).property⟩
      have eqn (i) := F.forestRoot_op tree ((F.child r).scope i) (fun k => a k i)
      exact (congrArg (· ∈ (F.child r).rows) (funext eqn)).mpr (F.closed r b h)
    | .inr ⟨_,a⟩ => a.val.closed (F.mem_forestDomains tree) cl (fun _ _ => rfl)

end ZhukCSP.Simplified.CompatibleCover
