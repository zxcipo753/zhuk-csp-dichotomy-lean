import ZhukCSP.LinearHiddenDomains
import ZhukCSP.MixedStrategyPrefixes

namespace ZhukCSP

/-- Lemma 8.5 directly on a single compatible subdirect relation. Its
intersection with the chosen box must be inhabited. The surrounding network
can be unsatisfiable. -/
theorem zhuk_8_5_relation {I : Type} [Fintype I] {A : I → Type} [∀ i, Fintype (A i)]
    {w : (i : I) → Op (A i) (m+2)} (hw : ∀ i, SpecialWNU (w i)) {R : Set ((i : I) → A i)}
    (cl : IsSubuniverse (singleAlg (piOp w)) R) (sd : CoordinateSubdirect R)
    {K : StrategyKind (m+2)} (bf : K = .linear ∨ K = .pc → ∀ i, BinaryFree (singleAlg (w i)))
    (cf : K = .pc → ∀ i, CenterFree (w i)) {C : (i : I) → Set (A i)}
    (minC : ∀ i, Minimal (fun B => B.Nonempty ∧ StrategyStage.DomainBlock K (w i) B) (C i))
    (hit : ∃ x ∈ R, ∀ i, x i ∈ C i) :
    ∀ i a, a ∈ C i → ∃ x ∈ R, (∀ j, x j ∈ C j) ∧ x i = a := by
  classical
  intro i a ha
  let : Nonempty I := ⟨i⟩
  let := Fintype.ofFinite R
  let op := subOp cl
  let ev (j) (x : R) := x.val j
  let U : Set R := {x | ∀ j, ev j x ∈ C j}
  have hom (j) : AlgHom (singleAlg op) (singleAlg (w j)) (ev j) := fun _ _ => rfl
  have onto (j) : Function.Surjective (ev j) := fun b => by
    obtain ⟨x,hx,e⟩ := sd j b; exact ⟨⟨x,hx⟩,e⟩
  obtain ⟨x,hx,pins⟩ := hit
  have ne : U.Nonempty := ⟨⟨x,hx⟩,pins⟩
  have special : SpecialWNU op := special_wnu_subOp (special_wnu_pi hw) cl
  have box : K.Block op U := K.box special hw hom onto (fun j =>
    StrategyStage.domainBlock_typed (hw j).1.2.1 (minC j).1.2 (minC j).1.1) ne
  have typed : StrategyStage.DomainBlock K (w i) (ev i '' U) := by
    cases K with
    | binary t => exact binary_term_image (hom i) (onto i) box
    | central => exact central_image_onto (hw i) (hom i) (onto i) box ne
    | pc => exact pc_image_block special (hw i) (cf rfl i) (bf (.inr rfl) i) (hom i) (onto i) box ne
    | linear =>
      exact linear_box_projection (fun j => (hw j).1.2.1) (fun j => (minC j).1.2)
        hom (bf (.inl rfl) i) (hom i) (onto i) ne
  have le : ev i '' U ⊆ C i := fun _ ⟨z,hz,e⟩ => e ▸ hz i
  obtain ⟨z,hz,e⟩ := (minC i).2 ⟨ne.image _,typed⟩ le ha
  exact ⟨z.val,z.property,hz,e⟩

/-- The local form for an existing table. Repeated variable occurrences
use a common domain, with coordinate agreement encoded in the row relation
whenever required. -/
theorem Table.reduced_rows_subdirect [Fintype A] (q : Table V A) {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v)) (cl : q.CompatibleOn D w)
    (sd : CoordinateSubdirect (q.typedRows D)) {K : StrategyKind (m+2)}
    (bf : K = .linear ∨ K = .pc → ∀ v, BinaryFree (singleAlg (w v)))
    (cf : K = .pc → ∀ v, CenterFree (w v))
    (minC : ∀ v, Minimal (fun B => B.Nonempty ∧ StrategyStage.DomainBlock K (w v) B) (domainFiber D E v))
    (hit : ∃ x ∈ q.typedRows D, ∀ i, x i ∈ domainFiber D E (q.scope i)) :
    ∀ i (a : DomainAt D (q.scope i)), (q.scope i,a.val) ∈ E →
      ∃ x ∈ q.typedRows D, (∀ j, (q.scope j,(x j).val) ∈ E) ∧ x i = a := by
  classical
  exact zhuk_8_5_relation (R := q.typedRows D) (C := fun i => domainFiber D E (q.scope i)) (fun i => hw (q.scope i)) (fun _ => cl) sd
    (fun eqn i => bf eqn (q.scope i)) (fun eqn i => cf eqn (q.scope i)) (fun i => minC (q.scope i)) hit

end ZhukCSP
