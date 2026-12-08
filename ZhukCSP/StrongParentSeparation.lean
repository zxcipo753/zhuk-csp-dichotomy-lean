import ZhukCSP.StarTagSaturations

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

/-- Lemma 97. All type-T congruences whose stars cover the first parent
separate a disjoint MT child from a strong second parent, assuming the
two parents meet. The induction ascends a fixed finite history. -/
theorem multi_separated_by_star_tags (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty) (miss : ¬ (C.elts ∩ D.elts).Nonempty)
    (c : X) (cc : c ∈ C.elts) (y : X) (dy : y ∈ D.elts) : ¬ StarTagAgreement t B c y := by
  classical
  have go (n : Nat) : ∀ {B C D : Subalg X} (hist : TaggedHistory (Subalg.full X) B), hist.length = n →
      Strong D (Subalg.full X) → MultiStep t C B → (B.elts ∩ D.elts).Nonempty →
      (¬ (C.elts ∩ D.elts).Nonempty) → c ∈ C.elts → y ∈ D.elts → ¬ StarTagAgreement t B c y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro B C D hist len root multi parents dis cC yD agree
      obtain ⟨P,V,pr,step,yv,old,vd,restore⟩ := saturated_multi_comparison hist.strong root multi cC yD agree
      have absent : ¬ (B.elts ∩ V.elts).Nonempty := fun ⟨x,bx,vx⟩ => dis ⟨x,restore ⟨bx,vx⟩,vd vx⟩
      obtain ⟨A,U,K,σ,path,short,edge,bu,av,uv⟩ := hist.first_disjoint V absent
      obtain ⟨d,bd,dd⟩ := parents
      have typed := crossing_multi_type path.strong pr edge step ⟨d,bu bd,old ⟨bd,dd⟩⟩ av uv
      have cb : c ∈ B.elts := by obtain ⟨_,_,_,mem⟩ := multi; exact ((mem c).mp cC).1
      exact ih path.length (len ▸ short) path rfl (step.strong_root pr) (single_multi_step ⟨σ,typed⟩)
        av uv (bu cb) yv (fun τ tag => agree τ ⟨tag.1,fun x bx y by' => tag.2 _ (edge.1.subset (bu bx)) _ (edge.1.subset (bu by'))⟩)
  exact go _ br.tagged.some rfl dr st hit miss cc dy

/-- Pointwise form of the separation. There is a globally typed
congruence distinguishing either chosen pair of representatives. -/
theorem distinguishing_parent_tag (br : Strong B (Subalg.full X)) (dr : Strong D (Subalg.full X))
    {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty) (miss : ¬ (C.elts ∩ D.elts).Nonempty)
    {c y} (cc : c ∈ C.elts) (dy : y ∈ D.elts) :
    ∃ σ, ParentStarTag t B σ ∧ ¬ σ.r c y := by
  classical
  by_contra! h
  exact multi_separated_by_star_tags br dr st hit miss c cc y dy h

end ZhukCSP.Simplified

