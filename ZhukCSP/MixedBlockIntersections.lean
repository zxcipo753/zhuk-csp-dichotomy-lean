import ZhukCSP.UniformStrongSteps
import ZhukCSP.AffineStrategyFibers

namespace ZhukCSP

/-- A binary absorber meets every inhabited center. Simultaneously request
all edges to the center witness by using the identity in its full power. -/
theorem binary_meets_center [Finite X] {w : Op X m} {B C : Set X} (hb : BinaryAbsorbs (singleAlg w) B)
    (nb : B.Nonempty) (hc : IsCentral w C) (nc : C.Nonempty) : (B ∩ C).Nonempty := by
  obtain ⟨_,K,_,_,v,R,hv,sd,cl,free,mem⟩ := hc
  obtain ⟨c,hc⟩ := nc
  let E (a : X) (z : K → K) := ∀ k, R a (z k)
  have comp : Compatible (singleAlg w) (singleAlg (piOp (fun _ : K => v))) E :=
    fun s x z h k => cl s x (fun i => z i k) (fun i => h i k)
  have abs := neighbor_absorbs comp (fun z => ⟨c,fun k => (mem c).mp hc (z k)⟩) hb
  obtain ⟨b,hb'⟩ := nb
  obtain ⟨k,hk⟩ := sd.1 b
  have all := binaryFree_pi (fun _ : K => hv.1.2.1) (fun _ => free) _ abs
    ⟨fun _ => k,b,hb',fun _ => hk⟩
  obtain ⟨a,ha,ea⟩ := Set.eq_univ_iff_forall.mp all id
  exact ⟨a,ha,(mem a).mpr ea⟩

/-- The image of a PC block under an epimorphism onto an eligible algebra
is itself a PC block. This is the one-coordinate box projection. -/
theorem pc_image_block [Fintype A] [Fintype B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (hv : SpecialWNU v) (cf : CenterFree v) (bf : BinaryFree (singleAlg v))
    {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f) (onto : Function.Surjective f)
    {U : Set A} (pc : PCSubuniverse w U) (ne : U.Nonempty) : PCSubuniverse v (f '' U) := by
  obtain ⟨a,ha⟩ := ne
  let : Nonempty A := ⟨a⟩
  have h := pc_block_box_projection (I := Unit) (M := singleAlg w) hv cf bf
    (fun _ => hw) (C := fun _ => U) (fun _ => pc) (f := fun _ => id) (fun _ _ _ => rfl)
    (fun _ => Function.surjective_id) hf onto (fun _ _ => ⟨a,ha,ha⟩)
  simpa using h.2

/-- Every label of a finite idempotent sum quotient persists on a nonlinear
block, including a PC block with several quotient factors. -/
theorem nonlinear_meets_sumFiber [Fintype A] {w : Op A (m+2)} (hw : SpecialWNU w)
    {B C : Set A} (hb : AbsorberOrCenter w B ∨ PCSubuniverse w B) (nb : B.Nonempty)
    (hc : SumFiber w C) (nc : C.Nonempty) : (B ∩ C).Nonempty := by
  obtain ⟨G,_,_,hi,f,onto,hom,mem⟩ := hc.onto_presentation nc
  have hv := special_sum_of_idempotent m hi
  have cf := sum_centerFree hi
  have bf := sum_binaryFree hi
  have all : Function.Surjective (fun a : B => f a.val) := by
    rcases hb with strong | pc
    · exact strong.onto nb hv cf bf hom onto
    · have e := sum_pc_block_full hi (pc_image_block hw hv cf bf hom onto pc nb)
      intro b
      obtain ⟨x,hx,ex⟩ := Set.eq_univ_iff_forall.mp e b
      exact ⟨⟨x,hx⟩,ex⟩
  obtain ⟨x,hx⟩ := all 0
  exact ⟨x.val,x.property,(mem _).mpr hx⟩

theorem strong_meets_pc_block [Fintype A] {w : Op A m} (hw : SpecialWNU w) {B C : Set A}
    (h : AbsorberOrCenter w B) (nb : B.Nonempty) (pc : PCSubuniverse w C) (nc : C.Nonempty) :
    (B ∩ C).Nonempty := by
  obtain ⟨a,ha⟩ := nc
  exact strong_meets_pc_pins (I := Unit) h nb (fun _ => hw) (C := fun _ => C) (fun _ => pc)
    (f := fun _ => id) (fun _ _ _ => rfl) (fun _ => Function.surjective_id) a (fun _ => ha) |>.imp
      (fun x hx => ⟨hx.1,hx.2 ()⟩)

end ZhukCSP
