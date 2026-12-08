import ZhukCSP.TreeCoverAtoms

namespace ZhukCSP.Simplified

/-- A support tree compiles into finitely many actual covering constraints.
Repeated columns use a common representative in the copied row and equality
to the remaining occurrences. The same compilation works for every box. -/
theorem literal_support_tree {J V W A : Type} {net : J → Table V A} {v : V}
    (t : SupportTree net v) (f : W → V) (place : t.Pos → W) (names : ∀ p, f (place p) = t.label p) :
    ∃ atoms : Finset (TreeAtom net f), ∀ (D : Domains V A) (s : W → A),
      (∀ p, (f (place p),s (place p)) ∈ D) →
      (t.Realizes D (s ∘ place) ↔ ∀ c ∈ atoms, c.Holds s) := by
  classical
  induction t with
  | leaf v =>
    refine ⟨∅,fun D s h => ⟨by simp,fun _ => ?_⟩⟩
    exact (congrArg (fun j => (j,s (place ())) ∈ D) (names ())).mp (h ())
  | meet l r left right =>
    let g := place ∘ Sum.inl
    let h := place ∘ Sum.inr
    obtain ⟨L,hl⟩ := left g (fun p => names (.inl p))
    obtain ⟨R,hr⟩ := right h (fun p => names (.inr p))
    let tie : TreeAtom net f := .tie (g l.root) (h r.root)
      (((names (.inl l.root)).trans l.label_root).trans ((names (.inr r.root)).trans r.label_root).symm)
    refine ⟨insert tie (L ∪ R),fun D s dom => ?_⟩
    change (l.Realizes D (s ∘ g) ∧ r.Realizes D (s ∘ h) ∧ s (g l.root) = s (h r.root)) ↔ _
    rw [hl D s (fun p => dom (.inl p)),hr D s (fun p => dom (.inr p)),Finset.forall_mem_insert,Finset.forall_mem_union]
    tauto
  | row r i kids ih =>
    let root (j) := place ⟨j,(kids j).root⟩
    have lab (j) : f (root j) = (net r).scope j := (names ⟨j,(kids j).root⟩).trans (kids j).label_root
    let key (j) : Set.range (net r).scope := ⟨_,j,rfl⟩
    let rep (z : Set.range (net r).scope) := z.property.choose
    have chooseName (j) : (net r).scope (rep (key j)) = (net r).scope j := (key j).property.choose_spec
    let shared (j) := root (rep (key j))
    let row : TreeAtom net f := .copy r shared (fun j => (lab _).trans (chooseName j))
      (fun j k eqn => congrArg (root ∘ rep) (Subtype.ext eqn : key j = key k))
    let tie (j) : TreeAtom net f := .tie (root j) (shared j) ((lab j).trans ((lab _).trans (chooseName j)).symm)
    choose L spec using fun j => ih j (fun p => place ⟨j,p⟩) (fun p => names ⟨j,p⟩)
    refine ⟨insert row ((Finset.univ.image tie) ∪ Finset.univ.biUnion L),fun D s dom => ?_⟩
    have kidsLaw (j) := spec j D s (fun p => dom ⟨j,p⟩)
    have mem (j) : ((net r).scope j,s (root j)) ∈ D := lab j ▸ dom ⟨j,(kids j).root⟩
    have unionLaw : (∀ c ∈ Finset.univ.biUnion L, c.Holds s) ↔ ∀ j, ∀ c ∈ L j, c.Holds s := by
      constructor
      · exact fun h j c hc => h c (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hc⟩)
      · intro h c hc; obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hc; exact h j c hj
    simp only [Finset.forall_mem_insert,Finset.forall_mem_union,Finset.forall_mem_image,
      unionLaw,Finset.mem_univ,forall_const]
    change ((net r).Valid D (s ∘ root) ∧ ∀ j, (kids j).Realizes D (fun p => s (place ⟨j,p⟩))) ↔
      ((s ∘ shared) ∈ (net r).rows ∧ (∀ j, s (root j) = s (shared j)) ∧ ∀ j, ∀ c ∈ L j, c.Holds s)
    constructor
    · rintro ⟨valid,sub⟩
      have eqn j : s (root j) = s (shared j) := valid.2.2 _ _ (chooseName j).symm
      exact ⟨(congrArg (· ∈ (net r).rows) (show s ∘ root = s ∘ shared from funext eqn)).mp valid.1,eqn,fun j => (kidsLaw j).mp (sub j)⟩
    · rintro ⟨original,eqn,sub⟩
      refine ⟨⟨(congrArg (· ∈ (net r).rows) (show s ∘ root = s ∘ shared from funext eqn)).mpr original,mem,fun j k e => ?_⟩,fun j => (kidsLaw j).mpr (sub j)⟩
      exact (eqn j).trans ((congrArg (s ∘ root ∘ rep) (Subtype.ext e : key j = key k)).trans (eqn k).symm)

end ZhukCSP.Simplified
