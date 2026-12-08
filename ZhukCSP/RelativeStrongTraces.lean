import ZhukCSP.DividingSaturations

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {D C B : Subalg X}

def Subalg.meet (D B : Subalg X) (ne : (D.elts ∩ B.elts).Nonempty) : Subalg X :=
  ⟨D.elts ∩ B.elts,ne,fun s x h => ⟨D.closed s x (fun i => (h i).1),B.closed s x (fun i => (h i).2)⟩⟩

/-- Trace a local step, including S, inside an independently chosen parent. -/
theorem local_step_on_meet {t σ} (edge : StepAt (.localStep t) σ C B)
    (live : (D.elts ∩ C.elts).Nonempty) (meet : MeetsBoth D.elts B) :
    let parent := D.meet B (live.mono (Set.inter_subset_inter_right _ edge.1.subset))
    let child := D.meet C live
    child = parent ∨ StepAt (.localStep t) σ child parent := by
  classical
  intro P U
  have sub : U.elts ⊆ P.elts := fun _ hx => ⟨hx.1,edge.1.subset hx.2⟩
  by_cases eqn : U.elts = P.elts
  · exact Or.inl (Subalg.ext eqn)
  obtain ⟨_,univ,kind⟩ := edge
  let g (z : P.alg) : B.alg := ⟨z.val,z.property.2⟩
  have hom : P.alg.Hom B.alg g := fun _ _ => rfl
  have pre : (Subtype.val ⁻¹' U.elts : Set P.alg) = g ⁻¹' (Subtype.val ⁻¹' C.elts) :=
    Set.ext (fun x => ⟨And.right,fun h => ⟨x.property.1,h⟩⟩)
  refine Or.inr ⟨Set.ssubset_iff_subset_ne.mpr ⟨sub,eqn⟩,univ,?_⟩
  rw [pre]
  cases t with
  | ba => exact preimage_absorbs hom kind
  | central => exact central_preimage hom kind
  | strong =>
    obtain ⟨V,small,⟨v,hv⟩,ba,cen⟩ := kind
    let G : Set X := Subtype.val '' V
    have back : (Subtype.val ⁻¹' G : Set B.alg) = V := Set.preimage_image_eq _ Subtype.val_injective
    obtain ⟨x,dx,bx,gx⟩ := meet G ⟨back.symm ▸ ba,back.symm ▸ cen⟩ ⟨v.val,v.property,v,hv,rfl⟩
    exact ⟨g ⁻¹' V,Set.preimage_mono small,⟨⟨x,dx,bx⟩,(Set.ext_iff.mp back (⟨x,bx⟩ : B.alg)).mp gx⟩,
      preimage_absorbs hom ba,central_preimage hom cen⟩

/-- A dividing pin keeps its ambient congruence and its type on every occupied
trace whose parent image is a singleton or the full quotient. -/
theorem factor_step_on_meet {t σ} (edge : StepAt (.factor t) σ C B)
    (live : (D.elts ∩ C.elts).Nonempty) (alt : ClassAlternative σ D.elts B) :
    let parent := D.meet B (live.mono (Set.inter_subset_inter_right _ edge.1.subset))
    let child := D.meet C live
    child = parent ∨ StepAt (.factor t) σ child parent := by
  classical
  intro P U
  have sub : U.elts ⊆ P.elts := fun _ hx => ⟨hx.1,edge.1.subset hx.2⟩
  by_cases eqn : U.elts = P.elts
  · exact Or.inl (Subalg.ext eqn)
  obtain ⟨_,F,ker,ty,star,free,q,cls⟩ := edge
  have pin (x) : x ∈ U.elts ↔ x ∈ P.elts ∧ F.map x = q := by
    change x ∈ D.elts ∩ C.elts ↔ (x ∈ D.elts ∩ B.elts ∧ _)
    rw [cls]; exact and_assoc.symm
  rcases alt with one | onto
  · obtain ⟨a,ha⟩ := live
    obtain ⟨pa,fa⟩ := (pin a).mp ha
    exact (eqn (Set.Subset.antisymm sub (fun x hx => (pin x).mpr
      ⟨hx,((ker _ _).mp (one x hx a pa)).trans fa⟩))).elim
  have img : P.image F.hom = B.image F.hom := by
    apply Subalg.ext; ext y; constructor
    · rintro ⟨x,hx,rfl⟩; exact ⟨x,hx.2,rfl⟩
    · rintro ⟨x,hx,rfl⟩; obtain ⟨z,hz,rz⟩ := onto x hx
      exact ⟨z,hz,(ker _ _).mp rz⟩
  exact Or.inr ⟨Set.ssubset_iff_subset_ne.mpr ⟨sub,eqn⟩,F,ker,ty,
    fun x hx y hy => star x hx.2 y hy.2,img.symm ▸ free,q,Set.ext pin⟩

end ZhukCSP.Simplified

