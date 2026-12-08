import ZhukCSP.AbsorbingDividingSteps
import ZhukCSP.CentralBoxes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B C E : Subalg X} {G : Set X}

/-- The simultaneous BA and central conditions in the current carrier. -/
def BothIn (G : Set X) (B : Subalg X) :=
  BinaryAbsorbs (algebra B.alg) (Subtype.val ⁻¹' G) ∧ Central (algebra B.alg) (Subtype.val ⁻¹' G)

theorem BothIn.restrict (h : BothIn G B) (inc : E.elts ⊆ B.elts) : BothIn G E := by
  let f (x : E.alg) : B.alg := ⟨x.val,inc x.property⟩
  have hom : E.alg.Hom B.alg f := fun _ _ => rfl
  exact ⟨preimage_absorbs hom h.1,central_preimage hom h.2⟩

/-- One step of Lemma 64. For a dividing step the image of the trace is
a nonempty binary absorber of the free quotient and therefore hits the
specified fibre. Local steps use the binary absorber/center intersection. -/
theorem step_meets_both {T} (step : Step T C B) (both : BothIn G B)
    (live : ∃ x ∈ B.elts, x ∈ G) : ∃ x ∈ C.elts, x ∈ G := by
  obtain ⟨σ,small,st⟩ := step
  have ne : (Subtype.val ⁻¹' G : Set B.alg).Nonempty := by
    obtain ⟨x,hx,hg⟩ := live; exact ⟨⟨x,hx⟩,hg⟩
  have cn : (Subtype.val ⁻¹' C.elts : Set B.alg).Nonempty := by
    obtain ⟨x,hx⟩ := C.live; exact ⟨⟨x,small.subset hx⟩,hx⟩
  have idem : (algebra B.alg).Idem := fun _ => B.alg.special.1.2.1
  cases T with
  | localStep t =>
    cases t with
    | ba =>
      obtain ⟨x,hx,hg⟩ := binary_meets_central idem st.2 both.2 cn ne
      exact ⟨x.val,hx,hg⟩
    | central =>
      obtain ⟨x,hg,hx⟩ := binary_meets_central idem both.1 st.2 ne cn
      exact ⟨x.val,hx,hg⟩
    | strong =>
      obtain ⟨U,sub,un,_,cen⟩ := st.2
      obtain ⟨x,hg,hx⟩ := binary_meets_central idem both.1 cen ne un
      exact ⟨x.val,sub hx,hg⟩
  | factor t =>
    obtain ⟨F,_,_,_,free,q,cls⟩ := st
    let f (x : B.alg) : (B.image F.hom).alg := ⟨F.map x.val,x.val,x.property,rfl⟩
    have hom : B.alg.Hom (B.image F.hom).alg f := fun s x => Subtype.ext (F.hom s _)
    have onto : Function.Surjective f := by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
    have all := free.1 _ (image_absorbs hom onto both.1) (ne.image f)
    obtain ⟨c,hc⟩ := C.live
    obtain ⟨cb,atq⟩ := (Set.ext_iff.mp cls c).mp hc
    obtain ⟨x,hg,eqn⟩ := Set.eq_univ_iff_forall.mp all (f ⟨c,cb⟩)
    exact ⟨x.val,(Set.ext_iff.mp cls _).mpr ⟨x.property,(congrArg Subtype.val eqn).trans atq⟩,hg⟩

/-- Lemma 64 for arbitrary mixed strong histories, including every type of
global dividing congruence. The simultaneous subuniverse is relative to B. -/
theorem strong_meets_both (path : Strong C B) (both : BothIn G B)
    (live : ∃ x ∈ B.elts, x ∈ G) : ∃ x ∈ C.elts, x ∈ G := by
  induction path with
  | refl => exact live
  | cons edge prev ih => exact step_meets_both edge (both.restrict prev.subset) (ih both live)

/-- At an S-free endpoint every simultaneous pin from an earlier parent
contains the entire endpoint. -/
theorem sfree_inside_both (path : Strong C B) (free : SFree C.alg) (both : BothIn G B)
    (live : ∃ x ∈ B.elts, x ∈ G) : C.elts ⊆ G := by
  obtain ⟨a,ha,hg⟩ := strong_meets_both path both live
  have typed := both.restrict path.subset
  have all := free _ ⟨(⟨a,ha⟩ : C.alg),hg⟩ typed.1 typed.2
  exact fun b hb => Set.eq_univ_iff_forall.mp all (⟨b,hb⟩ : C.alg)

end ZhukCSP.Simplified
