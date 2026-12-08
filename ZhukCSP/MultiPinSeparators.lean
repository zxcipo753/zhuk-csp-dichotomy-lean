import ZhukCSP.SinglePinSeparators

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C D : Subalg X}

/-- Saturate the competing parent in the separator quotient. At the first
loss on a homogeneous pin history, maximality passes to the larger child.
The image of that one pin then has its original type. -/
theorem multi_separator_local_tags (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) :
    ∃ P : Subalg X, Strong P (Subalg.full X) ∧ C.elts ⊆ P.elts ∧
      ∀ a b, ¬ F.kernel.r a b →
        ∃ τ, ParentStarTag t P τ ∧ (∀ x y, F.kernel.r x y → τ.r x y) ∧ ¬ τ.r a b := by
  classical
  obtain ⟨z,bz,dz⟩ := hit
  let _ : Nonempty F.target := ⟨F.map z⟩
  let S := D.saturate F
  have sr : Strong S (Subalg.full X) := strong_pull F.hom F.onto (forward_strong_root F.hom F.onto dr)
  have ds {y} (dy : y ∈ D.elts) : y ∈ S.elts := ⟨y,dy,rfl⟩
  have old : (S.elts ∩ B.elts).Nonempty := ⟨z,ds dz,bz⟩
  have dis : ¬ (S.elts ∩ C.elts).Nonempty := by
    rintro ⟨x,⟨y,dy,eqn⟩,cx⟩; exact sep.1 x cx y dy eqn.symm
  obtain ⟨P,U,σ,pr,edge,cu,meet,miss⟩ := (multi_factor_path br st).first_disjoint br S old dis
  have stable {x y} (h : F.kernel.r x y) (sy : y ∈ S.elts) : x ∈ S.elts := by
    obtain ⟨d,dd,e⟩ := sy; exact ⟨d,dd,e.trans h.symm⟩
  have sepU : MaximalSeparator U S F.kernel :=
    ⟨fun x ux y sy e => miss ⟨x,stable e sy,ux⟩,
      fun τ le avoid => sep.2 τ le (fun x cx y dy => avoid x (cu cx) y (ds dy))⟩
  have hp : (P.elts ∩ S.elts).Nonempty := Set.inter_comm S.elts P.elts ▸ meet
  have img := separated_single_pin_image F pr sr edge hp sepU.1
  exact ⟨P,pr,cu.trans edge.1.subset,fun _ _ e => maximal_separator_tag F pr sr (single_multi_step img) hp sepU e⟩

/-- The type conclusion of Lemma 25 for any irreducible maximal separator,
including quotient parents which contain a proper simultaneous absorber and
center. The star bound here holds on the intermediate parent from the first loss. -/
theorem irreducible_multi_separator_type (F : Factor X) (br : Strong B (Subalg.full X))
    (dr : Strong D (Subalg.full X)) {t} (st : MultiStep t C B) (hit : (B.elts ∩ D.elts).Nonempty)
    (sep : MaximalSeparator C D F.kernel) (irr : IrreducibleCongruence F.kernel) :
    t.matches F.target ∧ ∃ P : Subalg X, Strong P (Subalg.full X) ∧ C.elts ⊆ P.elts ∧
      ∀ x ∈ P.elts, ∀ y ∈ P.elts, congruenceStar F.kernel x y := by
  obtain ⟨P,pr,cp,tags⟩ := multi_separator_local_tags F br dr st hit sep
  obtain ⟨ty,stars⟩ := tag_of_irreducible_separator F.kernel irr tags
  exact ⟨DividingType.transfer ty (F.irreducible_iff.mp irr)
    ((factorOfCongruence X F.kernel).linear_iff_of_kernel F (factor_kernel_iff F.kernel)),P,pr,cp,stars⟩

end ZhukCSP.Simplified

