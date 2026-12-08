import ZhukCSP.LinearFactorTypes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

theorem simple_of_full_star (total : ∀ a b, congruenceStar (equalityCongruence (algebra X)) a b) :
    IsSimpleAlg (algebra X) := by
  classical
  intro θ
  by_cases h : ∀ a b, θ.r a b → a = b
  · exact Or.inl h
  · push Not at h
    obtain ⟨a,b,rel,ne⟩ := h
    exact Or.inr (fun x y => total x y _ {
      closed := θ.compat
      stable := fun e e' h => e ▸ e' ▸ h
      contains := fun _ _ e => e ▸ θ.refl _
      strict := ⟨a,b,rel,ne⟩ })

/-- On a BA- and center-free full-star factor, the 2024 incidence type
and the polynomial clone criterion give the same PC classification. -/
theorem full_star_pc_iff [Nontrivial X] (free : BACFree X)
    (total : ∀ a b, congruenceStar (equalityCongruence (algebra X)) a b) :
    DividingType.pc.matches X ↔ PolynomiallyComplete (algebra X) := by
  constructor
  · intro h
    rcases simple_pc_or_prime X.special free.1 free.relational (simple_of_full_star total) with pc | ⟨p,hp,e,law⟩
    · exact pc
    · exact (h.2 (linear_of_prime_presentation hp e law)).elim
  · intro pc
    obtain ⟨a,b,ne⟩ := exists_pair_ne X
    exact ⟨⟨a,b,total _ _,ne⟩,fun l => linear_not_polynomially_complete l pc⟩

theorem full_star_linear_iff [Nontrivial X] (free : BACFree X)
    (total : ∀ a b, congruenceStar (equalityCongruence (algebra X)) a b) :
    LinearEquality X ↔ ∃ p, p.Prime ∧ ∃ e : X ≃ ZMod p, ∀ x, e (X.op x) = ∑ j, e (x j) := by
  refine ⟨fun lin => ?_,fun ⟨_,hp,e,law⟩ => linear_of_prime_presentation hp e law⟩
  rcases simple_pc_or_prime X.special free.1 free.relational (simple_of_full_star total) with pc | ⟨p,hp,e,law⟩
  · exact (linear_not_polynomially_complete lin pc).elim
  · exact ⟨p,hp,e,law⟩

/-- A root dividing block forces the *global* factor to be free and have
full equality star. The definitions initially assert these properties only
on the image of the parent. -/
theorem root_factor_data [Nonempty X] (F : Factor X)
    (bound : ∀ x ∈ (Subalg.full X).elts, ∀ y ∈ (Subalg.full X).elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree ((Subalg.full X).image F.hom).alg) :
    BACFree F.target ∧ ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b := by
  have hom : ((Subalg.full X).image F.hom).alg.Hom F.target Subtype.val := fun _ _ => rfl
  refine ⟨free.image hom (fun q => ?_),fun a b => ?_⟩
  · obtain ⟨x,rfl⟩ := F.onto q; exact ⟨⟨F.map x,x,trivial,rfl⟩,rfl⟩
  · obtain ⟨x,rfl⟩ := F.onto a; obtain ⟨y,rfl⟩ := F.onto b; exact bound x trivial y trivial

/-- The PC pin in Theorem 42 is a genuine fibre of a surjection to a
nontrivial polynomially complete algebra in the original formalization. -/
theorem root_pc_factor [Nonempty X] {C : Subalg X} (step : Step (.factor .pc) C (Subalg.full X)) :
    ∃ F : Factor X, Nontrivial F.target ∧ BACFree F.target ∧ PolynomiallyComplete (algebra F.target) ∧
      ∃ q, C.elts = {x | F.map x = q} := by
  obtain ⟨_,_,F,_,ty,bd,fr,q,cls⟩ := step
  obtain ⟨a,b,_,ne⟩ := ty.1
  let _ : Nontrivial F.target := ⟨a,b,ne⟩
  obtain ⟨free,total⟩ := root_factor_data F bd fr
  exact ⟨F,inferInstance,free,(full_star_pc_iff free total).mp ty,q,cls.trans
    (Set.ext (fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩))⟩

end ZhukCSP.Simplified
