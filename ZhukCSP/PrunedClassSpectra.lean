import ZhukCSP.ClassSynchronizedSolutions
import ZhukCSP.TreeAttachmentLifting

namespace ZhukCSP.Simplified.Synchronized

variable {I V J A Q : Type} [Finite I] [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (K : I → CompatibleCover net S) (z : V) (key : A → Q)

noncomputable def anchorBox (D : Domains V A) (z : V) (key : A → Q) (q : Q) : Domains V A := by
  classical exact D.filter (fun p => p.1 = z → key p.2 = q)

omit [Fintype A] in
theorem mem_anchorBox {D : Domains V A} {q : Q} (v : V) (a : A) :
    (v,a) ∈ anchorBox D z key q ↔ (v,a) ∈ D ∧ (v=z → key a=q) := by classical simp [anchorBox]

omit [Finite I] in
/-- The spectrum of each tree-augmented component is computed on maximal
one-consistent reductions of the original network. The class pins apply at
every copy of the anchor, including copies inside the attached trees. -/
theorem attached_class_iff [DecidableEq V] [DecidableEq A] [Fintype J]
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (D : Domains V A) (tree : ∀ v, SupportTree net v)
    (test : ∀ q v a, (tree v).Holds (anchorBox D z key q) a ↔ (v,a) ∈ enforce net (anchorBox D z key q))
    (i : I) (q : Q) :
    feasibleClass (fun j => (K j).attachTrees tree cl) z key D i q ↔
      ∃ y : (K i).Vars → A, (∀ v, ((K i).map.parent v,y v) ∈ enforce net (anchorBox D z key q)) ∧
        ∀ r, ((K i).child r).Satisfied y := by
  let F := K i
  let E := anchorBox D z key q
  constructor
  · rintro ⟨s,dom,rows,pins⟩
    have inside (v) := (F.mem_forestDomains tree (D := E) v (s v)).mpr
      ((mem_anchorBox z key _ _).mpr ⟨dom v,pins v⟩)
    obtain ⟨real,heads⟩ := (F.forest_solution tree E s).mp ⟨inside,rows⟩
    exact ⟨s ∘ F.forestRoot tree,fun v => (test q _ _).mp
      (((tree _).holds_iff_realizes _).mpr ⟨_,real v,rfl⟩),heads⟩
  · rintro ⟨y,inside,heads⟩
    obtain ⟨s,root,dom,atoms⟩ := (F.forest_extension tree E y).mp (fun v => (test q _ _).mpr (inside v))
    have parent v := (mem_anchorBox z key _ _).mp ((F.mem_forestDomains tree _ _).mp (dom v))
    refine ⟨s,fun v => (parent v).1,?_,fun v => (parent v).2⟩
    rintro (r | ⟨v,a⟩)
    · change (F.child r).Satisfied (s ∘ F.forestRoot tree); exact root.symm ▸ heads r
    · exact atoms v a.val a.property

/-- The single synchronized covering used in structural Case 2 has a parent
box solution exactly when the whole family admits a common surviving class. -/
theorem synchronized_pruned_solution [Fintype J] [Fintype Q] [DecidableEq V] [DecidableEq A]
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (D : Domains V A) :
    ∃ tree : ∀ v, SupportTree net v,
      let L := fun i => (K i).attachTrees tree cl
      (∃ s, NetworkSolution (table L z key) (domains L z D) s) ↔
        ∃ a, (z,a) ∈ D ∧ ∀ i, ∃ y : (K i).Vars → A,
          (∀ v, ((K i).map.parent v,y v) ∈ enforce net (anchorBox D z key (key a))) ∧
          ∀ r, ((K i).child r).Satisfied y := by
  choose tree test using fun v => uniform_class_tree net (anchorBox D z key) v
  refine ⟨tree,?_⟩
  intro L
  rw [solution_iff]
  exact exists_congr (fun a => and_congr_right (fun _ => forall_congr' (fun i =>
    attached_class_iff K z key cl D tree (fun q v => test v q) i (key a))))

end ZhukCSP.Simplified.Synchronized
