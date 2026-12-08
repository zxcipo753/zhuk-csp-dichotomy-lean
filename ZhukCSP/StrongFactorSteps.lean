import ZhukCSP.StrongHomomorphisms
import ZhukCSP.GlobalCongruenceStars
import ZhukCSP.FourTypes

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m}

theorem BACFree.image {f : X → Y} (h : X.Hom Y f) (onto : Function.Surjective f)
    (free : BACFree X) : BACFree Y := by
  have lift {C : Set Y} (ne : C.Nonempty) : (f ⁻¹' C).Nonempty := by
    obtain ⟨y,hy⟩ := ne; obtain ⟨x,rfl⟩ := onto y; exact ⟨x,hy⟩
  have down {C : Set Y} (all : f ⁻¹' C = Set.univ) : C = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr; intro y; obtain ⟨x,rfl⟩ := onto y
    exact Set.eq_univ_iff_forall.mp all x
  exact ⟨fun C b ne => down (free.1 _ (preimage_absorbs h b) (lift ne)),
    fun C c ne => down (free.2 _ (central_preimage h c) (lift ne))⟩

theorem BACFree.image_subalg (B : Subalg X) {f : X → Y} (h : X.Hom Y f)
    (free : BACFree B.alg) : BACFree (B.image h).alg := by
  let g (x : B.alg) : (B.image h).alg := ⟨f x.val, x.val,x.property,rfl⟩
  have hom : B.alg.Hom (B.image h).alg g := fun s x => Subtype.ext (h s _)
  apply free.image hom
  rintro ⟨_,y,hy,rfl⟩; exact ⟨⟨y,hy⟩,rfl⟩

def Factor.fibre (F : Factor X) (B : Subalg X) (b : B.elts) : Subalg X where
  elts := {x ∈ B.elts | F.map x = F.map b.val}
  live := ⟨b.val,b.property,rfl⟩
  closed := by
    intro s x h
    refine ⟨B.closed s _ (fun i => (h i).1),?_⟩
    rw [F.hom,show (F.map ∘ x) = fun _ => F.map b.val from funext (fun i => (h i).2)]
    exact F.target.special.1.2.1 _

theorem Factor.fibre_step (F : Factor X) (B : Subalg X) (b : B.elts) {T}
    (ty : DividingType.matches T F.target)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts, congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    (free : BACFree (B.image F.hom).alg) (other : ∃ d ∈ B.elts, F.map d ≠ F.map b.val) :
    StepAt (.factor T) F.kernel (F.fibre B b) B := by
  obtain ⟨d,hd,ne⟩ := other
  exact ⟨Set.ssubset_iff_exists.mpr ⟨fun _ h => h.1,d,hd,fun h => ne h.2⟩,
    F,fun _ _ => Iff.rfl,ty,star,free,F.map b.val,rfl⟩

/-- A strict stable extension of equality in a polynomially complete algebra
contains every ordered pair, by interpolation with unary polynomials. -/
theorem pc_full_star {M : Alg S A} (pc : PolynomiallyComplete M) (c d : A) :
    congruenceStar (equalityCongruence M) c d := by
  classical
  intro Q h
  obtain ⟨a,b,ab,ne⟩ := h.strict
  let f : Op A 1 := fun x => if x 0 = a then c else d
  obtain ⟨t,ht⟩ := pc 1 f
  have rel := compatible_term h.closed t (x := Sum.elim (fun _ => a) id)
    (y := Sum.elim (fun _ => b) id) (fun j => by cases j <;> first | exact ab | exact h.contains _ _ rfl)
  change a ≠ b at ne
  simpa [ht,f,Ne.symm ne] using rel

/-- A nontrivial BA- and center-free carrier has a global factor with full
equality star. This also covers a proper parent when that parent itself
is chosen as the ambient algebra. -/
theorem full_star_factor [Nontrivial X] (free : BACFree X) :
    ∃ F : Factor X, Nontrivial F.target ∧ ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b := by
  obtain ⟨θ,hn,_,pc | ⟨p,hp,e,_,law⟩⟩ := fourTypes_quotient X.special free.1
    (fun C h => free.2 C (central_of_relational h))
  · exact ⟨factorOfCongruence X θ,hn,fun a b => pc_full_star pc a b⟩
  · let F := factorOfCongruence X θ
    let _ : Fact p.Prime := ⟨hp⟩
    let v := sumOp (K := ZMod p) (m+2)
    have hom : AlgHom (algebra F.target) (singleAlg v) e := fun _ x => law x
    have hv := special_wnu_image F.target.special hom e.surjective
    let Q : StrategyCarrier m := ⟨ZMod p,inferInstance,v,hv⟩
    let G : Factor X := ⟨Q,e ∘ F.map,StrategyCarrier.hom_comp hom F.hom,e.surjective.comp F.onto⟩
    exact ⟨G,inferInstanceAs (Nontrivial (ZMod p)),prime_equality_star p m hv.1.2.1⟩

end ZhukCSP.Simplified
