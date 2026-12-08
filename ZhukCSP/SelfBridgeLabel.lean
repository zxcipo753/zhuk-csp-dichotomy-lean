import ZhukCSP.BridgeDifference
import ZhukCSP.Bridges
import ZhukCSP.PrimeBridgeRestriction

namespace ZhukCSP

/-- Zhuk 8.17.1. A compatible self-bridge with full diagonal relation
produces a prime coordinate detecting the congruence, supported on precisely
its least strict stable extension. -/
theorem prime_label_of_self_bridge [Fintype A] {w : Op A m} (hw : SpecialWNU w)
    {θ : Congruence (singleAlg w)} (irr : IrreducibleCongruence θ)
    (F : Bridge θ θ) (diag : ∀ a b, F.rel (a,a) (b,b)) :
    ∃ (p : Nat) (_ : p.Prime), Idempotent (sumOp (K := ZMod p) m) ∧
      Nonempty (PrimeBridgeLabel θ p) := by
  classical
  let B := Quotient θ.toSetoid
  let _ := Fintype.ofFinite B
  let q : A → B := Quotient.mk θ.toSetoid
  let v := θ.quotAlg.op ()
  have hf : AlgHom (singleAlg w) (singleAlg v) q := fun s x => quotient_hom θ s x
  have hv := special_wnu_image hw hf Quotient.mk_surjective
  let E (a b : B) := ∃ x y, congruenceStar θ x y ∧ q x = a ∧ q y = b
  have star := star_strict irr
  have lift (a b : A) : E (q a) (q b) ↔ congruenceStar θ a b := by
    refine ⟨?_,fun h => ⟨a,b,h,rfl,rfl⟩⟩
    rintro ⟨x,y,h,hx,hy⟩; exact star.stable (Quotient.exact hx) (Quotient.exact hy) h
  have ec : Compatible (singleAlg v) (singleAlg v) E := by
    intro s x y h; choose a b he hx hy using h
    exact ⟨w a,w b,star.closed s a b he,(hf s a).trans (congrArg v (funext hx)),
      (hf s b).trans (congrArg v (funext hy))⟩
  have er (a : B) : E a a := by
    obtain ⟨x,rfl⟩ := (Quotient.mk_surjective : Function.Surjective q) a
    exact (lift _ _).mpr (star.contains _ _ (θ.refl x))
  have em : MinimalReflexive v E := by
    refine ⟨ec,er,?_,?_⟩
    · obtain ⟨a,b,h,n⟩ := irr; exact ⟨q a,q b,(lift a b).mpr h,fun g => n (Quotient.exact g)⟩
    · intro Q cq rq _ off a b hab
      let R (x y : A) := Q (q x) (q y)
      have ex : StrictExtension θ R := {
        closed := by
          intro s x y h; change Q (q (w x)) (q (w y))
          exact (show q (w x) = v (q ∘ x) from hf s x).symm ▸
            (show q (w y) = v (q ∘ y) from hf s y).symm ▸ cq s _ _ h
        stable := by
          intro x x' y y' hx hy h; change Q (q x') (q y')
          rwa [← show q x = q x' from Quotient.sound hx,← show q y = q y' from Quotient.sound hy]
        contains := by intro x y h; change Q (q x) (q y); rw [show q x = q y from Quotient.sound h]; exact rq _
        strict := by
          obtain ⟨u,t,hu,ne⟩ := off
          obtain ⟨x,rfl⟩ := (Quotient.mk_surjective : Function.Surjective q) u
          obtain ⟨y,rfl⟩ := (Quotient.mk_surjective : Function.Surjective q) t
          exact ⟨x,y,hu,fun h => ne (Quotient.sound h)⟩ }
      obtain ⟨x,y,h,rfl,rfl⟩ := hab
      exact h R ex
  let T (a b c d : B) := ∃ (x y z t : A) (s : A × A), q x = a ∧ q y = b ∧ q z = c ∧ q t = d ∧
    F.rel (x,y) s ∧ F.rel (z,t) s
  have G : DiagonalBridge v E := {
    rel := T
    closed := by
      intro x y z t h; choose a b c d s ha hb hc hd h1 h2 using h
      exact ⟨w a,w b,w c,w d,((singleAlg w).prod (singleAlg w)).op () s,
        (hf () a).trans (congrArg v (funext ha)),(hf () b).trans (congrArg v (funext hb)),
        (hf () c).trans (congrArg v (funext hc)),(hf () d).trans (congrArg v (funext hd)),
        F.closed () (fun i => (a i,b i)) s h1,F.closed () (fun i => (c i,d i)) s h2⟩
    diag := by
      intro u t
      obtain ⟨a,rfl⟩ := (Quotient.mk_surjective : Function.Surjective q) u
      obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective q) t
      exact ⟨a,a,b,b,(a,a),rfl,rfl,rfl,rfl,diag a a,diag b a⟩
    identical := by
      rintro _ _ ⟨a,b,h,rfl,rfl⟩; obtain ⟨s,hs⟩ := h _ F.left_extension
      exact ⟨a,b,a,b,s,rfl,rfl,rfl,rfl,hs,hs⟩
    detects := by
      rintro _ _ _ _ ⟨a,b,c,d,s,rfl,rfl,rfl,rfl,h1,h2⟩
      exact Quotient.eq.trans (((F.detects h1).trans (F.detects h2).symm).trans Quotient.eq.symm)
    symm := by
      rintro _ _ _ _ ⟨a,b,c,d,s,rfl,rfl,rfl,rfl,h1,h2⟩
      exact ⟨c,d,a,b,s,rfl,rfl,rfl,rfl,h2,h1⟩ }
  obtain ⟨p,hp,idem,⟨L⟩⟩ := difference_label_of_bridge hv em G
  refine ⟨p,hp,idem,⟨⟨fun a b z => L.rel (q a) (q b) z,?_,fun a b =>
    (L.projection _ _).trans (lift a b),fun h => Quotient.eq.symm.trans (L.detects h)⟩⟩⟩
  intro x y z h
  rw [show q (w x) = v (q ∘ x) from hf () x,show q (w y) = v (q ∘ y) from hf () y]
  exact L.closed _ _ _ h

end ZhukCSP
