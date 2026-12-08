import ZhukCSP.SingleTreeCover
import ZhukCSP.PrunedClassSpectra
import ZhukCSP.ScopedCrucialSelection

namespace ZhukCSP.Simplified

variable {V J A Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- All children of the distinguished variable carry the same class. The
class itself is existentially chosen and can vary between weakened rows. -/
def commonClassBox (F : CompatibleCover net S) (B : Domains V A) (z : V) (key : A → Q) :
    Set (DomainAssignment F.domains) :=
  {x | (∀ v, (F.map.parent v,(x v).val) ∈ B) ∧ ∃ q, ∀ v, F.map.parent v=z → key (x v).val=q}

/-- The empty surviving-class case of 41 produces a subdirect crucial
weakening of a single tree. Every pair of its occurrences tracks an original
walk, and the parent box remains feasible before the common class is imposed. -/
theorem no_surviving_class_tree [DecidableEq A] [DecidableEq V] [Fintype J] [Fintype Q]
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (one : OneConsistent net S.domains)
    (B : Domains V A) (le : B ⊆ S.domains) (oneB : OneConsistent net B)
    (inh : ∀ v, ∃ a, (v,a) ∈ B) (z : V) (key : A → Q)
    (dead : ∀ q a, (z,a) ∉ enforce net (Synchronized.anchorBox B z key q)) :
    ∃ F : CompatibleCover net S, (∀ r, Function.Injective (F.child r).scope) ∧
      CrucialRows F.child F.domains F.map.stage.op (commonClassBox F B z key) ∧
      SolutionsSubdirect F.child F.domains ∧
      (∃ s, NetworkSolution F.child F.domains s ∧ ∀ v, (F.map.parent v,s v) ∈ B) ∧
      ∀ i j, ∃ p : Walk net (F.map.parent i) (F.map.parent j), ∀ a b, p.Connects S.domains a b →
        ∃ s, NetworkSolution F.child F.domains s ∧ s i=a ∧ s j=b := by
  classical
  let box := Synchronized.anchorBox B z key
  obtain ⟨t,test⟩ := uniform_class_tree net box z
  let raw := singleTreeCover t cl
  let F := raw.uniqueScopes
  let _ : Fintype raw.Vars := @Fintype.ofFinite _ raw.finiteVars
  have norm (r : F.Rows) := (raw.child r).unique_injective raw.domains
  have rows (s : t.Pos → A) (dom : ∀ p, (t.label p,s p) ∈ S.domains) (k : F.Rows) :=
    (raw.child k).unique_solution raw.domains s (fun p => (mem_occurrenceDomains t p _).mpr (dom p))
  choose hval hmem using inh
  let init : DomainAssignment F.domains := fun p => ⟨hval (t.label p),(mem_occurrenceDomains t _ _).mpr (le (hmem _))⟩
  have live : (commonClassBox F B z key).Nonempty :=
    ⟨init,fun p => hmem _,key (hval z),fun p e => congrArg (key ∘ hval) e⟩
  have empty : ¬ ∃ x ∈ commonClassBox F B z key, x ∈ tableSolutions F.child F.domains := by
    rintro ⟨x,⟨dom,q,same⟩,sol⟩
    have real := (single_tree_solution t cl (box q) x.values).mp
      ⟨fun p => (mem_occurrenceDomains t _ _).mpr ((Synchronized.mem_anchorBox z key _ _).mpr ⟨dom p,same p⟩),
       fun k => (rows _ (fun p => le (dom p)) k).mp (sol k)⟩
    exact dead q _ ((test q _).mp (((t.holds_iff_realizes _).mpr ⟨_,real,rfl⟩)))
  obtain ⟨T,cr⟩ := select_scoped_crucial norm F.closed live empty
  let W : CompatibleCover net S := ⟨F.Vars,T.Index,F.finiteVars,T.finite,T.table,F.domains,F.map.comp T.cover,fun k => T.compatible k⟩
  have extend (s : t.Pos → A) (real : t.Realizes S.domains s) : NetworkSolution W.child W.domains s := by
    have sol := (single_tree_solution t cl _ s).mpr real
    exact T.cover.solution (s := s) ⟨sol.1,fun k => (rows s (SupportTree.mem_of_realizes real) k).mpr (sol.2 k)⟩
  refine ⟨W,fun k => norm (T.origin k),cr,?_,?_,?_⟩
  · intro p a ha
    obtain ⟨w,eqn⟩ := t.coord_onto one p rfl ⟨a,(mem_occurrenceDomains t _ _).mp ha⟩
    exact ⟨_,extend _ w.property,congrArg Subtype.val eqn⟩
  · obtain ⟨s,real,_⟩ := t.fill_root oneB (hmem z)
    exact ⟨s,extend s (t.realizes_mono le real),SupportTree.mem_of_realizes real⟩
  · intro i j
    obtain ⟨p,ext⟩ := t.occurrence_pair_extension one i j
    exact ⟨p,fun a b h => by obtain ⟨s,real,ea,eb⟩ := ext a b h; exact ⟨s,extend s real,ea,eb⟩⟩

end ZhukCSP.Simplified
