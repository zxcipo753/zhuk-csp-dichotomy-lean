import ZhukCSP.CenterEssential

namespace ZhukCSP.Simplified

/-- The two arms in the definition of a central subalgebra in arXiv:2404.01080, §2.2. -/
def arms (C : Set A) (b : A) : Set (A × A) :=
  {p | (p.1 = b ∧ p.2 ∈ C) ∨ (p.1 ∈ C ∧ p.2 = b)}

structure Central (M : Alg S A) (C : Set A) : Prop where
  absorbs : Absorbing M C Set.univ
  excludes : ∀ b ∉ C, (b,b) ∉ generated (M.prod M) (arms C b)

theorem central_of_relational [Finite A] {w : Op A k} {C : Set A} (h : IsCentral w C) :
    Central (singleAlg w) C := by
  refine ⟨central_absorbing h,fun b miss edge => central_cross_excludes h miss ?_⟩
  apply generated_le (generated_closed _ _) _ edge
  rintro ⟨x,y⟩ (⟨rfl,hy⟩ | ⟨hx,rfl⟩)
  · exact generated_contains _ _ ⟨Or.inr rfl,Or.inl hy,Or.inr hy⟩
  · exact generated_contains _ _ ⟨Or.inl hx,Or.inr rfl,Or.inl hx⟩

theorem central_universe (M : Alg S A) : Central M Set.univ :=
  ⟨⟨1,by decide,Set.Subset.rfl,fun _ _ _ => trivial,fun _ _ _ => trivial,
    .var 0,fun _ _ _ _ => trivial⟩,fun _ miss => (miss trivial).elim⟩

theorem generated_map {M : Alg S A} {N : Alg S B} {f : A → B} (hom : AlgHom M N f)
    {G : Set A} {H : Set B} (map : ∀ x ∈ G, f x ∈ H) {x} (hx : x ∈ generated M G) :
    f x ∈ generated N H := by
  obtain ⟨t,rfl⟩ := hx
  let lift (a : G) : H := ⟨f a.val,map _ a.property⟩
  refine ⟨t.subst (fun a => .var (lift a)),?_⟩
  rw [Term.eval_subst,hom_term hom]
  rfl

theorem central_preimage {M : Alg S A} {N : Alg S B} {f : A → B} (h : AlgHom M N f)
    {U : Set B} (c : Central N U) : Central M (f ⁻¹' U) := by
  obtain ⟨k,hk⟩ := c.absorbs
  refine ⟨⟨k,preimage_absorbs h hk⟩,fun b miss e => c.excludes (f b) miss ?_⟩
  let g (p : A × A) := (f p.1,f p.2)
  have hom : AlgHom (M.prod M) (N.prod N) g :=
    fun s x => Prod.ext (h s fun i => (x i).1) (h s fun i => (x i).2)
  apply generated_map hom _ e
  rintro ⟨x,y⟩ (⟨rfl,hy⟩ | ⟨hx,rfl⟩)
  · exact Or.inl ⟨rfl,hy⟩
  · exact Or.inr ⟨hx,rfl⟩

theorem central_intersection {M : Alg S A} {B C : Set A} (b : Central M B) (c : Central M C) :
    Central M (B ∩ C) := by
  refine ⟨absorbing_inter b.absorbs c.absorbs,fun x miss e => ?_⟩
  have smaller {U : Set A} (sub : B ∩ C ⊆ U) : (x,x) ∈ generated (M.prod M) (arms U x) := by
    apply generated_le (generated_closed _ _) _ e
    rintro ⟨s,t⟩ (⟨rfl,ht⟩ | ⟨hs,rfl⟩)
    · exact generated_contains _ _ (Or.inl ⟨rfl,sub ht⟩)
    · exact generated_contains _ _ (Or.inr ⟨sub hs,rfl⟩)
  by_cases mem : x ∈ B
  · exact c.excludes x (fun h => miss ⟨mem,h⟩) (smaller Set.inter_subset_right)
  · exact b.excludes x mem (smaller Set.inter_subset_left)

end ZhukCSP.Simplified
