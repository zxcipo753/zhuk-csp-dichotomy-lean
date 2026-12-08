import ZhukCSP.StrategyBlockTraces

namespace ZhukCSP

/-- Restrict one typed predicate to the witness algebra for a later step.
Both the image and the surviving predicate can have any of the four types. -/
theorem StrategyKind.trace [Fintype A] [Finite X] {w : Op A (m+2)} {v : Op X (m+2)}
    (hw : SpecialWNU w) (hv : SpecialWNU v) {g : X → A} (hg : AlgHom (singleAlg v) (singleAlg w) g)
    {K L : StrategyKind (m+2)} (image : L.Block w (Set.range g)) {C : Set A}
    (hc : K.Block w C) (hit : (g ⁻¹' C).Nonempty) : K.Block v (g ⁻¹' C) := by
  cases K with
  | binary t =>
    refine ⟨hit,Set.subset_univ _,?_,fun _ _ _ => trivial,?_⟩
    · intro s x h; change g ((singleAlg v).op s x) ∈ C
      rw [hg]; exact hc.closed s _ h
    · intro x j _ h; change g (t.eval _ x) ∈ C
      rw [hom_term hg]; exact hc.absorbs _ j (fun _ => trivial) h
  | central => exact central_preimage_meets hv hg hc hit
  | pc => exact L.pc_trace hw hg image hc hit
  | linear => exact SumFiber.preimage hc hg

theorem StrategyKind.inter_family {I : Type} [Fintype I] [Fintype X] {w : Op X k}
    (hw : SpecialWNU w) {K : StrategyKind k} {C : I → Set X} (h : ∀ i, K.Block w (C i))
    (hit : ∃ x, ∀ i, x ∈ C i) : K.Block w {x | ∀ i, x ∈ C i} := by
  cases K with
  | binary t => exact binary_term_box (M := singleAlg w) (f := fun _ => id) (fun _ _ _ => rfl) h hit
  | central => exact central_finite_inter hw h hit
  | pc => exact pc_finite_inter h
  | linear => exact SumFiber.inter_family h

/-- A jointly feasible box of uniform type, pulled back from the
coordinate algebras of a subdirect relation, has that type on the relation. -/
theorem StrategyKind.box {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)] [Fintype X]
    {w : Op X (m+2)} {v : ∀ i, Op (A i) (m+2)} (hw : SpecialWNU w) (hv : ∀ i, SpecialWNU (v i))
    {f : ∀ i, X → A i} (hf : ∀ i, AlgHom (singleAlg w) (singleAlg (v i)) (f i))
    (onto : ∀ i, Function.Surjective (f i)) {K : StrategyKind (m+2)}
    {C : ∀ i, Set (A i)} (hc : ∀ i, K.Block (v i) (C i)) (hit : ∃ x, ∀ i, f i x ∈ C i) :
    K.Block w {x | ∀ i, f i x ∈ C i} := by
  obtain ⟨a,ha⟩ := hit
  apply K.inter_family hw (C := fun i => f i ⁻¹' C i) _ ⟨a,ha⟩
  intro i
  let : Nonempty (A i) := ⟨f i a⟩
  have range : IsCentral (v i) (Set.range (f i)) := (Set.range_eq_univ.mpr (onto i)) ▸ central_univ (hv i)
  exact K.trace (L := .central) (hv i) hw (hf i) range (hc i) ⟨a,ha i⟩

/-- Pairwise witnesses for PC blocks give a simultaneous witness. Project
to the one-element algebra to forget every coordinate after imposing the box. -/
theorem pc_family_hit {I : Type} [Fintype I] [Fintype X] [Nonempty X] {w : Op X m}
    (hw : SpecialWNU w) {C : I → Set X} (h : ∀ i, PCSubuniverse w (C i))
    (pairs : ∀ i j, ∃ x, x ∈ C i ∧ x ∈ C j) : ∃ x, ∀ i, x ∈ C i := by
  let v : Op Unit m := fun _ => ()
  have hv : SpecialWNU v := ⟨⟨hw.1.1,fun _ => rfl,fun _ _ _ _ => rfl⟩,fun _ _ _ => rfl⟩
  have full (U : Set Unit) (ne : U.Nonempty) : U = Set.univ := by
    obtain ⟨a,ha⟩ := ne; exact Set.eq_univ_iff_forall.mpr (fun b => (Subsingleton.elim a b) ▸ ha)
  obtain ⟨_,⟨x,hx,_⟩⟩ := (pc_block_box_projection (M := singleAlg w) hv (fun U _ => full U)
    (fun U _ => full U) (fun _ => hw) h (f := fun _ => id) (fun _ _ _ => rfl)
    (fun _ => Function.surjective_id) (g := fun _ => ()) (fun _ _ => rfl)
    (fun _ => ⟨Classical.choice inferInstance,rfl⟩) pairs).1
  exact ⟨x,hx⟩

/-- Add one predicate to a family with a joint witness. Its pairwise
intersections with the old predicates give all pairs for the enlarged family. -/
theorem hit_with_one_more {I X : Type} {C : I → Set X} {U : Set X}
    (hu : U.Nonempty) (joint : ∃ x, ∀ i, x ∈ C i) (each : ∀ i, (U ∩ C i).Nonempty)
    (glue : let F := Option.elim' U C
            (∀ i j, ∃ x, x ∈ F i ∧ x ∈ F j) → ∃ x, ∀ i, x ∈ F i) :
    ∃ x ∈ U, ∀ i, x ∈ C i := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨a,ha⟩ := joint
  obtain ⟨x,hx⟩ := glue (fun i j => by
    cases i with
    | none => cases j with
              | none => exact ⟨u,hu,hu⟩
              | some j => exact each j
    | some i => cases j with
                | none => obtain ⟨b,h,k⟩ := each i; exact ⟨b,k,h⟩
                | some j => exact ⟨a,ha i,ha j⟩)
  exact ⟨x,hx none,fun i => hx (some i)⟩

end ZhukCSP
