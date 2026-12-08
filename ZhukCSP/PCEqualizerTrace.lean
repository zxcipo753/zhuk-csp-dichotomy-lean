import ZhukCSP.PCDiagonalSurjection
import ZhukCSP.PCStrongIntersection

namespace ZhukCSP

/-- On the equalizer of two coordinate maps, every defining PC factor
is still reached if every possible identified value has an old witness. -/
theorem pc_equalizer_trace [Fintype X] [Fintype B] {u : Op X m} {v : Op B m}
    (hu : SpecialWNU u) (iv : Idempotent v) {l r : X → B}
    (hl : AlgHom (singleAlg u) (singleAlg v) l) (hr : AlgHom (singleAlg u) (singleAlg v) r)
    (onto : ∀ b, ∃ x, l x = b ∧ r x = b) {C : Set X} (pc : PCSubuniverse u C)
    (ne : ∃ x, l x = r x) :
    let closed : IsSubuniverse (singleAlg u) {x | l x = r x} := fun s z h =>
      (hl s z).trans ((congrArg v (funext h)).trans (hr s z).symm)
    PCSubuniverse (subOp closed) (Subtype.val ⁻¹' C) := by
  classical
  dsimp only
  obtain ⟨n,θ,c,good,mem⟩ := pc
  let E := {x | l x = r x}
  have ce : IsSubuniverse (singleAlg u) E :=
    fun s z h => (hl s z).trans ((congrArg v (funext h)).trans (hr s z).symm)
  have eqn : (Subtype.val ⁻¹' C : Set E) = {x | ∀ i, (θ i).r x.val (c i)} := Set.ext (fun x => mem _)
  rw [eqn]; apply pc_finite_inter (C := fun i => {x : E | (θ i).r x.val (c i)}); intro i
  let mk := Quotient.mk (θ i).toSetoid
  let w := (θ i).quotAlg.op ()
  have hom : AlgHom (singleAlg u) (singleAlg w) mk := quotient_hom _
  have hw := special_wnu_image hu hom Quotient.mk_surjective
  let R (a : Quotient (θ i).toSetoid) (b d : B) := ∃ x, mk x = a ∧ l x = b ∧ r x = d
  obtain ⟨p,_⟩ := ne
  let : Nonempty (Quotient (θ i).toSetoid) := ⟨mk p⟩
  have cl : TripleCompatible w v v R := by
    intro a b d h; choose z za zb zd using h
    exact ⟨u z,(hom () z).trans (congrArg w (funext za)),(hl () z).trans (congrArg v (funext zb)),
      (hr () z).trans (congrArg v (funext zd))⟩
  have rows (a) : ∃ b d, R a b d := by obtain ⟨x,rfl⟩ := Quotient.mk_surjective a; exact ⟨_,_,x,rfl,rfl,rfl⟩
  have diag (b) : ∃ a, R a b b := by obtain ⟨x,h,k⟩ := onto b; exact ⟨_,x,rfl,h,k⟩
  have all := zhuk_7_19 hw (good i).2.2 (good i).2.1 (good i).1 iv cl rows diag
  have ep : Function.Surjective (fun x : E => mk x.val) := by
    intro a; obtain ⟨b,x,h,e₁,e₂⟩ := all a; exact ⟨⟨x,e₁.trans e₂.symm⟩,h⟩
  rw [show {x : E | (θ i).r x.val (c i)} = {x | mk x.val = mk (c i)} from
    Set.ext (fun _ => ⟨Quotient.sound,Quotient.exact⟩)]
  exact pc_hom_fiber hw (w := subOp ce) (fun s z => hom s (fun j => (z j).val)) ep
    (good i).1 (good i).2.1 (good i).2.2 _

end ZhukCSP
