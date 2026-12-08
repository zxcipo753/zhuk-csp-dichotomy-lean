import ZhukCSP.LinearStarSubalgebras
import ZhukCSP.DividingTableConsistency
import ZhukCSP.LinearQuotientCoordinates

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- Every element belongs to a minimal MT block of its parent. The class
through the element is unchanged if the basepoint is moved within it. -/
theorem minimal_class_through (T : DividingType) (B : Subalg X) (b : B.elts) :
    ∃ C : Subalg X, MinimalMulti T C B ∧ b.val ∈ C.elts ∧
      ∀ a, a ∈ C.elts ↔ a ∈ B.elts ∧ ∀ σ, DividesParent T B σ → σ.r a b.val := by
  obtain ⟨C,multi,cls⟩ := common_class T B b
  refine ⟨C,⟨⟨C,rfl,multi⟩,?_⟩,(cls _).mpr ⟨b.property,fun σ _ => σ.refl _⟩,cls⟩
  rintro _ ⟨P,rfl,n,F,steps,rows⟩ le x hx
  obtain ⟨y,hy⟩ := P.live
  have iy := (cls y).mp (le hy)
  have ix := (cls x).mp hx
  apply (rows x).mpr
  refine ⟨ix.1,fun j => ?_⟩
  obtain ⟨σ,st⟩ := steps j
  have d : DividesParent T B σ := ⟨_,st⟩
  exact factor_pin_stable st ix.1 (((rows y).mp hy).2 j) (σ.trans (ix.2 σ d) (σ.symm (iy.2 σ d)))

variable [Nonempty X]

/-- At the full parent, the linear dividing congruences are exactly the
full-star linear congruences used in the definition of the parameter space. -/
theorem full_linear_divides_iff (σ : Congruence (algebra X)) :
    DividesParent .linear (Subalg.full X) σ ↔ FullStarLinear σ := by
  let F := factorOfCongruence X σ
  let B := Subalg.full X
  have ker : F.kernel = σ := congruence_ext_rel (factor_kernel_iff σ)
  constructor
  · rintro ⟨U,step⟩
    exact ⟨(F.step_matches (ker.symm ▸ step)).2,fun a b => (dividing_tag_star step).2 a trivial b trivial⟩
  · rintro ⟨lin,full⟩
    have total (x y : F.target) : congruenceStar (equalityCongruence (algebra F.target)) x y := by
      obtain ⟨a,rfl⟩ := F.onto x; obtain ⟨b,rfl⟩ := F.onto y
      exact (quotient_star_iff σ a b).mp (full a b)
    obtain ⟨u,v,_,ne⟩ := lin.1
    obtain ⟨a,rfl⟩ := F.onto u; obtain ⟨b,rfl⟩ := F.onto v
    have free := linear_star_subalgebra_free lin (B.image F.hom) (fun x _ y _ => total x y)
    exact ⟨_,ker ▸ F.fibre_step B ⟨b,trivial⟩ (T := .linear) ⟨lin.1,lin⟩
      (fun x _ y _ => total _ _) free ⟨a,trivial,ne⟩⟩

theorem LinearQuotientChart.minimal_class (P : LinearQuotientChart X) (q : P.group) :
    ∃ C : Subalg X, MinimalMulti .linear C (Subalg.full X) ∧ ∀ a, a ∈ C.elts ↔ P.classOf a = q := by
  obtain ⟨b,hb⟩ := q.property
  obtain ⟨C,mc,_,cls⟩ := minimal_class_through .linear (Subalg.full X) ⟨b,trivial⟩
  refine ⟨C,mc,fun a => ?_⟩
  have same : P.classOf a = q ↔ P.read a = P.read b := by
    rw [hb]; exact Subtype.ext_iff
  rw [cls,same,P.read_kernel,← full_linear_intersection]
  exact ⟨fun h σ ds => h.2 σ ((full_linear_divides_iff σ).mpr ds),
    fun h => ⟨trivial,fun σ ds => h σ ((full_linear_divides_iff σ).mp ds)⟩⟩

end ZhukCSP.Simplified
