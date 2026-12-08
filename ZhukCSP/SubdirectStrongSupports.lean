import ZhukCSP.StrongMeetTheorem
import ZhukCSP.SaturatedStrongSteps

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {R : X → Y → Prop}

noncomputable abbrev relationCarrier (cl : Compatible (algebra X) (algebra Y) R) : StrategyCarrier m :=
  (X.prod Y).sub {p | R p.1 p.2} (fun s x h => cl s (fun i => (x i).1) (fun i => (x i).2) h)

def neighbors (R : X → Y → Prop) (B : Subalg X) : Set Y := {y | ∃ x ∈ B.elts, R x y}

/-- Corollary 79 and the simultaneous meeting statement on a binary subdirect
relation. Pull both histories to the algebra of actual tuples. -/
theorem subdirect_strong_supports [Nonempty X] [Nonempty Y] (cl : Compatible (algebra X) (algebra Y) R) (sd : Subdirect R)
    {B : Subalg X} {E : Subalg Y} (b : Strong B (Subalg.full X)) (e : Strong E (Subalg.full Y))
    (hit : (neighbors R B ∩ E.elts).Nonempty) :
    MeetsBoth (neighbors R B) E ∧
      ∀ {C t σ}, StepAt (.factor t) σ C E → ClassAlternative σ (neighbors R B) E := by
  let W := relationCarrier cl
  let f (p : W) := p.val.1
  let g (p : W) := p.val.2
  have hf : W.Hom X f := fun _ _ => rfl
  have hg : W.Hom Y g := fun _ _ => rfl
  have sf (x : X) : ∃ p, f p = x := by obtain ⟨y,h⟩ := sd.1 x; exact ⟨⟨(x,y),h⟩,rfl⟩
  have sg (y : Y) : ∃ p, g p = y := by obtain ⟨x,h⟩ := sd.2 y; exact ⟨⟨(x,y),h⟩,rfl⟩
  obtain ⟨y,⟨x,bx,xy⟩,ey⟩ := hit
  let _ : Nonempty W := ⟨⟨(x,y),xy⟩⟩
  let L := B.preimage hf sf
  let H := E.preimage hg sg
  have bp : Strong L (Subalg.full W) := strong_pull hf sf b
  have ep : Strong H (Subalg.full W) := strong_pull hg sg e
  have live : (H.elts ∩ L.elts).Nonempty := ⟨⟨(x,y),xy⟩,ey,bx⟩
  constructor
  · intro G both occ
    let f' (p : H.alg) : E.alg := ⟨g p.val,p.property⟩
    have hf' : H.alg.Hom E.alg f' := fun _ _ => rfl
    have bc : BothIn (g ⁻¹' G) H := ⟨preimage_absorbs hf' both.1,central_preimage hf' both.2⟩
    obtain ⟨z,ez,gz⟩ := occ
    obtain ⟨p,hp⟩ := sg z
    have occ' : (H.elts ∩ (g ⁻¹' G)).Nonempty := ⟨p,(show g p ∈ E.elts from hp.symm ▸ ez),(show g p ∈ G from hp.symm ▸ gz)⟩
    obtain ⟨w,lw,hw,gw⟩ := simultaneous_mixed_intersection ep bp live _ bc occ'
    exact ⟨g w,⟨f w,lw,w.property⟩,hw,gw⟩
  · intro C t σ st
    have lifted := stepAt_pull hg sg st
    rcases dividing_mixed_intersection ep.tagged.some bp.tagged.some live lifted with h | all
    · left
      rintro y ⟨⟨a,ba,ay⟩,ey⟩ z ⟨⟨b,bb,bz⟩,ez⟩
      exact h.2 (⟨(a,y),ay⟩ : W) ⟨ba,ey⟩ (⟨(b,z),bz⟩ : W) ⟨bb,ez⟩
    · right; intro z ez
      obtain ⟨p,hp⟩ := sg z
      obtain ⟨u,⟨lu,hu⟩,rel⟩ := all p (show g p ∈ E.elts from hp.symm ▸ ez)
      exact ⟨g u,⟨⟨f u,lu,u.property⟩,hu⟩,(congrArg (σ.r (g u)) hp).mp rel⟩

/-- The set of right neighbors of B after recording the left quotient labels. -/
def quotientIncidence (R : X → Y → Prop) (B : Subalg X) (F : Factor X) (q : (B.image F.hom).alg) (y : Y) :=
  ∃ x ∈ B.elts, F.map x = q.val ∧ R x y

theorem quotientIncidence_compatible (cl : Compatible (algebra X) (algebra Y) R) (B : Subalg X) (F : Factor X) :
    Compatible (algebra (B.image F.hom).alg) (algebra Y) (quotientIncidence R B F) := by
  intro s q y h; choose x bx eqn rel using h
  exact ⟨X.op x,B.closed s x bx,(F.hom s _).trans (congrArg F.target.op (funext eqn)),cl s x y rel⟩

theorem quotientIncidence_support (R : X → Y → Prop) (B : Subalg X) (F : Factor X) :
    support (quotientIncidence R B F) = neighbors R B := by
  ext y; constructor
  · rintro ⟨_,x,bx,_,xy⟩; exact ⟨x,bx,xy⟩
  · rintro ⟨x,bx,xy⟩; exact ⟨⟨_,x,bx,rfl⟩,x,bx,rfl,xy⟩

end ZhukCSP.Simplified

