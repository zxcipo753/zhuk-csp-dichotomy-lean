import ZhukCSP.CentralObstructions
import ZhukCSP.BinaryStrategyRefinement
import ZhukCSP.CentralStrategies

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) k}

/-- Lemma 35. The given inclusion-maximal reduction agrees with the greatest
one, and the witness is one occurrence tree for each variable. -/
theorem maximal_tree_reduction {E : Domains V A}
    (maximal : Maximal (fun F => F ⊆ D ∧ OneConsistent net F) E) :
    E = enforce net D ∧ ∀ v, ∃ t : SupportTree net v, ∀ a, (v,a) ∈ E ↔
      ∃ s, t.Realizes D s ∧ s t.root = a := by
  have spec := enforce_spec net D
  have sub := spec.2.2 E maximal.1.1 maximal.1.2
  have eqn := Finset.Subset.antisymm sub (maximal.2 ⟨spec.1,spec.2.1⟩ sub)
  refine ⟨eqn,fun v => ?_⟩
  obtain ⟨t,h⟩ := enforce_tree_domains net D v
  exact ⟨t,fun a => eqn ▸ ((h a).trans (t.holds_iff_realizes a))⟩

/-- The full BA pin-extension clause of Lemma 37. The parent may be any
inhabited one-consistent reduction with its induced compatible operations. -/
theorem binary_pin_extension (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)}
    (ne : B.Nonempty) (ba : BinaryAbsorbs (singleAlg (w u)) B) :
    ∃ E, StrategyReduction net D (fun v => BinaryAbsorbs (singleAlg (w v))) E ∧ domainFiber D E u ⊆ B := by
  classical
  obtain ⟨_,sub,closed,ambient,t,abs⟩ := ba
  let C := Function.update (fun v => (Set.univ : Set (DomainAt D v))) u B
  have blocks (v) : BinaryBlock (singleAlg (w v)) t (C v) Set.univ := by
    by_cases e : v = u
    · subst v; simpa [C] using (show BinaryBlock _ t B Set.univ from ⟨ne,sub,closed,ambient,abs⟩)
    · obtain ⟨a,ha⟩ := inh v
      simpa [C,e] using full_binary_block (M := singleAlg (w v)) t (D := Set.univ)
        ⟨⟨a,ha⟩,trivial⟩ (fun _ _ _ => trivial)
  obtain ⟨E,red,inside,_⟩ := minimal_binary_domain_box one cl blocks
  refine ⟨E,⟨red.subset,red.one,red.inhabited,fun v => ?_⟩,by simpa [C] using inside u⟩
  have h := red.typed v
  exact ⟨by decide,h.subset,h.closed,h.ambient,t,h.absorbs⟩

omit [Fintype J] [DecidableEq V] [DecidableEq A] in
/-- Tree projection for the generated-cross definition of a center. -/
theorem geometric_tree_projection (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) {C : ∀ v, Set (DomainAt D v)}
    (hc : ∀ v, Central (singleAlg (w v)) (C v)) {v} (t : SupportTree net v)
    (pairs : ∀ p q : t.Pos, ∃ z : t.relation D, z.val p ∈ C (t.label p) ∧ z.val q ∈ C (t.label q)) :
    let U := SupportTree.coord t.root t.label_root '' t.box C
    U.Nonempty ∧ Central (singleAlg (w v)) U := by
  classical
  let := Fintype.ofFinite t.Pos
  let _ : Nonempty t.Pos := ⟨t.root⟩
  let _ (p : t.Pos) := Fintype.ofFinite (DomainAt D (t.label p))
  have hom (p : t.Pos) := t.coord_hom cl p rfl
  obtain ⟨z,hz⟩ := geometric_pairwise_intersection (fun i => (hw (t.label i)).1.2.1) (fun i => hc (t.label i)) hom pairs
  exact ⟨⟨_,z,hz,rfl⟩,central_projection (fun _ => (t.realization_special cl hw).1.2.1)
    hom (fun p => hc (t.label p)) (t.coord_hom cl t.root t.label_root) (t.coord_onto one t.root t.label_root)⟩

/-- Central pin extension under the precise return-path test on the parent.
Cycle consistency of that parent supplies the test for every inhabited pin. -/
theorem central_pin_extension (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (inh : ∀ v, ∃ a, (v,a) ∈ D) {u} {B : Set (DomainAt D u)}
    (hb : B.Nonempty) (hc : Central (singleAlg (w u)) B) (loops : LoopsMeet net u B) :
    ∃ E, StrategyReduction net D (fun v => Central (singleAlg (w v))) E ∧ domainFiber D E u ⊆ B := by
  have seed := StrategyReduction.full (P := fun v => Central (singleAlg (w v))) one inh (fun _ => central_universe _)
  have sub : B ⊆ domainFiber D D u := fun a _ => a.property
  let C := refineAt D D u B
  have typed (v) : Central (singleAlg (w v)) (C v) := by
    by_cases e : v = u
    · subst v; simpa [C,refineAt_same sub] using hc
    · simpa [C,refineAt_other e] using seed.typed v
  exact ⟨_,enforce_box_reduction C (fun v t => geometric_tree_projection one cl hw typed t
    (t.refineAt_pairs one seed.subset seed.one seed.inhabited hb sub loops)),(enforce_refineAt_subset net sub).2⟩

end ZhukCSP.Simplified
