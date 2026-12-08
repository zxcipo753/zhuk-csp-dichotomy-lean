import ZhukCSP.LinkedFreeRelations
import ZhukCSP.StrongStepExistence
import ZhukCSP.CompatibleFactorImages

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

def SeparatesParent (B : Subalg X) (δ : Congruence (algebra X)) := ∃ a ∈ B.elts, ∃ b ∈ B.elts, ¬ δ.r a b

theorem maximal_separating_congruence (B : Subalg X) (σ : Congruence (algebra X)) (sep : SeparatesParent B σ) :
    ∃ δ : Congruence (algebra X), (∀ a b, σ.r a b → δ.r a b) ∧ SeparatesParent B δ ∧
      ∀ τ : Congruence (algebra X), (∀ a b, δ.r a b → τ.r a b) →
        SeparatesParent B τ → ∀ a b, τ.r a b → δ.r a b := by
  let graph (θ : Congruence (algebra X)) : Set (X × X) := {p | θ.r p.1 p.2}
  let P (r : Set (X × X)) := ∃ θ, r = graph θ ∧ SeparatesParent B θ
  obtain ⟨_,sub,maximal⟩ := Finite.exists_le_maximal (show P (graph σ) from ⟨σ,rfl,sep⟩)
  obtain ⟨δ,rfl,sp⟩ := maximal.1
  refine ⟨δ,fun a b h => sub (a := (a,b)) h,sp,fun τ le h => ?_⟩
  have back : graph τ ⊆ graph δ := maximal.2 (show P (graph τ) from ⟨τ,rfl,h⟩) (fun p hp => le p.1 p.2 hp)
  exact fun a b e => back (a := (a,b)) e

/-- A larger global congruence induces a surjection between the two
images of a specified parent, even when the parent is proper. -/
theorem free_larger_quotient (B : Subalg X) {σ δ : Congruence (algebra X)}
    (le : ∀ a b, σ.r a b → δ.r a b) (free : BACFree (B.image (factorOfCongruence X σ).hom).alg) :
    BACFree (B.image (factorOfCongruence X δ).hom).alg := by
  let F := factorOfCongruence X σ
  let G := factorOfCongruence X δ
  have eqn (a b : X) (e : F.map a = F.map b) : G.map a = G.map b := Quotient.sound (le a b (Quotient.exact e))
  let H := G.descend F.hom F.onto eqn
  have square (a : X) : H.map (F.map a) = G.map a := G.descend_map F.hom F.onto eqn a
  let h (y : (B.image F.hom).alg) : (B.image G.hom).alg := ⟨H.map y.val,by
    obtain ⟨a,ha,he⟩ := y.property; exact ⟨a,ha,(square a).symm.trans (congrArg H.map he)⟩⟩
  have hh : (B.image F.hom).alg.Hom (B.image G.hom).alg h := fun s x => Subtype.ext (H.hom s _)
  apply free.image hh
  rintro ⟨_,a,ha,rfl⟩
  exact ⟨⟨F.map a,a,ha,rfl⟩,Subtype.ext (square a)⟩

/-- Lemma 93 for every parent preserving paths of reflexive compatible
relations. The strict extension is first replaced by its link congruence.
Maximality makes the parent connected there. Restricting paths and applying
Lemma 70 forces the original extension to contain the whole parent square. -/
theorem dividing_above (B : Subalg X) (σ : Congruence (algebra X)) (sep : SeparatesParent B σ)
    (free : BACFree (B.image (factorOfCongruence X σ).hom).alg)
    (restricts : ∀ R : X → X → Prop, Compatible (algebra X) (algebra X) R → (∀ a, R a a) →
      ∀ a b : B.elts, Relation.EqvGen R a.val b.val → Relation.EqvGen (fun x y : B.elts => R x.val y.val) a b) :
    ∃ δ : Congruence (algebra X), (∀ a b, σ.r a b → δ.r a b) ∧ SeparatesParent B δ ∧
      BACFree (B.image (factorOfCongruence X δ).hom).alg ∧ ∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar δ a b := by
  classical
  obtain ⟨δ,le,sp,maximal⟩ := maximal_separating_congruence B σ sep
  let F := factorOfCongruence X δ
  let Q := (B.image F.hom).alg
  have fq : BACFree Q := free_larger_quotient B le free
  let g (x : B.alg) : Q := ⟨F.map x.val,x.val,x.property,rfl⟩
  have hg : B.alg.Hom Q g := fun s x => Subtype.ext (F.hom s _)
  have onto : Function.Surjective g := by rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩
  let _ : Nonempty Q := ⟨g ⟨B.live.choose,B.live.choose_spec⟩⟩
  refine ⟨δ,le,sp,fq,fun a ha b hb R extn => ?_⟩
  have diag (x) := extn.contains x x (δ.refl x)
  let η := linkedCongruence extn.closed (show Subdirect R from ⟨fun x => ⟨x,diag x⟩,fun x => ⟨x,diag x⟩⟩)
  have edge {x y} (e : R x y) : η.r x y := ⟨0,y,e,diag y⟩
  have collapse : ¬ SeparatesParent B η := by
    intro se
    obtain ⟨x,y,xy,ne⟩ := extn.strict
    exact ne (maximal η (fun c d h => edge (extn.contains c d h)) se x y (edge xy))
  have path (u v : B.alg) : Relation.EqvGen (fun x y : B.alg => R x.val y.val) u v := by
    apply restricts R extn.closed diag
    apply (eqv_iff_overlap extn.closed diag u.val v.val).mpr
    exact Classical.byContradiction (fun h => collapse ⟨u.val,u.property,v.val,v.property,h⟩)
  have cl : Compatible (algebra B.alg) (algebra B.alg) (fun x y : B.alg => R x.val y.val) :=
    fun s x y h => extn.closed s _ _ h
  obtain ⟨u,v,hu,hv,uv⟩ := reflexive_image_full hg onto fq cl (fun x => diag x.val) path (g ⟨a,ha⟩) (g ⟨b,hb⟩)
  exact extn.stable (Quotient.exact (congrArg Subtype.val hu)) (Quotient.exact (congrArg Subtype.val hv)) uv

end ZhukCSP.Simplified
