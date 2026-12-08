import ZhukCSP.ReplacementDividingFactors
import ZhukCSP.UniversalColumnAbsorption

namespace ZhukCSP.Simplified

variable {X Y : StrategyCarrier m} {B C : Subalg X} {f : X → Y}

/-- The linked case of Lemma 94. The image of every selected fibre contains
the simultaneous binary absorber and center of complete columns. -/
theorem linked_fibre_image (hom : X.Hom Y f) (F : Factor X)
    (free : BACFree (B.image F.hom).alg) (q : F.target)
    (cls : C.elts = {x ∈ B.elts | F.map x = q}) (pairs : LabelPairs (kernelCongruence hom).r B F) :
    C.image hom = B.image hom ∨ Step (.localStep .strong) (C.image hom) (B.image hom) := by
  classical
  let L := (B.image F.hom).alg
  let H := (B.image hom).alg
  let _ : Nonempty L := (B.image F.hom).live.to_subtype
  let _ : Nonempty H := (B.image hom).live.to_subtype
  let J (i : L) (j : H) := ∃ x ∈ B.elts, F.map x = i.val ∧ f x = j.val
  have sd : Subdirect J := by
    constructor
    · rintro ⟨_,x,bx,rfl⟩; exact ⟨⟨_,x,bx,rfl⟩,x,bx,rfl,rfl⟩
    · rintro ⟨_,x,bx,rfl⟩; exact ⟨⟨_,x,bx,rfl⟩,x,bx,rfl,rfl⟩
  have comp : Compatible (algebra L) (algebra H) J := by
    intro s i j h; choose x bx ex fx using h
    exact ⟨X.op x,B.closed s _ bx,(F.hom s _).trans (congrArg F.target.op (funext ex)),
      (hom s _).trans (congrArg Y.op (funext fx))⟩
  have linked (i j : L) : ∃ n, overlapPower J n i j := by
    obtain ⟨x,bx,y,by',ex,ey,xy⟩ := pairs i j
    exact ⟨0,⟨_,x,bx,rfl⟩,⟨x,bx,ex,rfl⟩,⟨y,by',ey,Eq.symm xy⟩⟩
  obtain ⟨live,ba,cen⟩ := linked_fullColumns comp sd free linked
  by_cases eqn : (C.image hom).elts = (B.image hom).elts
  · exact Or.inl (Subalg.ext eqn)
  obtain ⟨a,ca⟩ := C.live
  have inC := Set.ext_iff.mp cls
  obtain ⟨ba',fa⟩ := (inC a).mp ca
  refine Or.inr ⟨universalCongruence _,Set.ssubset_iff_subset_ne.mpr
    ⟨Set.image_mono (fun x hx => ((inC x).mp hx).1),eqn⟩,fun _ _ => trivial,fullColumns J,?_,live,ba,cen⟩
  intro d hd
  obtain ⟨x,bx,fx,xd⟩ := hd (⟨q,a,ba',fa⟩ : L)
  exact ⟨x,(inC _).mpr ⟨bx,fx⟩,xd⟩

/-- In the nonlinked branch the descended congruence has exactly the original
fibres on B. Its pullback is adjacent to the original dividing kernel. -/
theorem nonlinked_fibre_image [Nonempty X] (hist : Strong B (Subalg.full X)) (hom : X.Hom Y f)
    (onto : Function.Surjective f) (F : Factor X) (free : BACFree (B.image F.hom).alg)
    (star : ∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y))
    {q} (cls : C.elts = {x ∈ B.elts | F.map x = q}) (proper : C.elts ⊂ B.elts)
    (miss : ¬ LabelPairs (kernelCongruence hom).r B F) :
    ∃ (G : Factor Y), StepAt (.factor .dividing) G.kernel (C.image hom) (B.image hom) ∧
      AdjacentCongruences F.kernel (G.kernel.pull hom) ∧
      ∀ x ∈ B.elts, ∀ y ∈ B.elts, F.map x = F.map y ↔ G.map (f x) = G.map (f y) := by
  let h := hist.tagged.some
  obtain ⟨P,le,agree,ty,freeP,starP,adj⟩ := replacement_divisor h F star free (kernelCongruence hom) miss
  let G := P.descend hom onto le
  have sq (x : X) : G.map (f x) = P.map x := P.descend_map hom onto le x
  have eqv (x) (hx : x ∈ B.elts) (y) (hy : y ∈ B.elts) := agree x y (h.fixed x y hx hy)
  have img : (B.image hom).image G.hom = B.image P.hom := by
    apply Subalg.ext; ext p
    exact ⟨fun ⟨_,⟨x,bx,rfl⟩,ep⟩ => ⟨x,bx,(sq x).symm.trans ep⟩,
      fun ⟨x,bx,ep⟩ => ⟨_,⟨x,bx,rfl⟩,(sq x).trans ep⟩⟩
  have extCon {α β : Congruence (algebra X)} (e : ∀ a b, α.r a b ↔ β.r a b) : α = β := by
    obtain ⟨α,_⟩ := α; obtain ⟨β,_⟩ := β; cases Setoid.ext e; rfl
  have kEq : G.kernel.pull hom = P.kernel := by
    apply extCon
    intro x y
    change (G.map (f x) = G.map (f y)) ↔ P.map x = P.map y
    exact (congrArg₂ Eq (sq x) (sq y)).to_iff
  obtain ⟨a,ca⟩ := C.live
  obtain ⟨ba,fa⟩ := (Set.ext_iff.mp cls a).mp ca
  have imageCls (z) : z ∈ (C.image hom).elts ↔ z ∈ (B.image hom).elts ∧ G.map z = P.map a := by
    constructor
    · rintro ⟨x,cx,rfl⟩
      obtain ⟨bx,fx⟩ := (Set.ext_iff.mp cls x).mp cx
      exact ⟨⟨x,bx,rfl⟩,(sq x).trans ((eqv x bx a ba).mp (fx.trans fa.symm))⟩
    · rintro ⟨⟨x,bx,rfl⟩,ex⟩
      exact ⟨x,(Set.ext_iff.mp cls x).mpr ⟨bx,((eqv x bx a ba).mpr ((sq x).symm.trans ex)).trans fa⟩,rfl⟩
  obtain ⟨_,b,bb,missC⟩ := Set.ssubset_iff_exists.mp proper
  have small : (C.image hom).elts ⊂ (B.image hom).elts := Set.ssubset_iff_exists.mpr
    ⟨Set.image_mono proper.subset,_,⟨b,bb,rfl⟩,fun hz => missC ((Set.ext_iff.mp cls b).mpr
      ⟨bb,((eqv b bb a ba).mpr ((sq b).symm.trans ((imageCls _).mp hz).2)).trans fa⟩)⟩
  refine ⟨G,⟨small,G,fun _ _ => Iff.rfl,ty,?_,img.symm ▸ freeP,_,Set.ext imageCls⟩,kEq.symm ▸ adj,?_⟩
  · rintro _ ⟨x,bx,rfl⟩ _ ⟨y,by',rfl⟩; rw [sq,sq]; exact starP x bx y by'
  · intro x bx y by'; rw [sq,sq]; exact eqv x bx y by'

end ZhukCSP.Simplified

