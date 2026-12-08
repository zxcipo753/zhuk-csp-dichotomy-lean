import ZhukCSP.PCStrategyPairs

namespace ZhukCSP

def AbsorberOrCenter [Finite X] (w : Op X m) (U : Set X) :=
  BinaryAbsorbs (singleAlg w) U ∨ IsCentral w U

theorem AbsorberOrCenter.closed [Finite X] {w : Op X m} {U : Set X} (h : AbsorberOrCenter w U) :
    IsSubuniverse (singleAlg w) U := h.elim (fun b => b.2.2.1) central_subuniverse

theorem AbsorberOrCenter.onto [Finite X] [Finite A] {w : Op X m} {v : Op A m} {U : Set X}
    (h : AbsorberOrCenter w U) (ne : U.Nonempty) (hv : SpecialWNU v)
    (cf : CenterFree v) (bf : BinaryFree (singleAlg v)) {f : X → A}
    (hf : AlgHom (singleAlg w) (singleAlg v) f) (onto : Function.Surjective f) :
    Function.Surjective (fun x : U => f x.val) := by
  have e : f '' U = Set.univ := h.elim
    (fun c => bf _ (image_absorbs hf onto c) (ne.image f))
    (fun c => cf _ (central_image_onto hv hf onto c ne) (ne.image f))
  intro a; obtain ⟨x,hx,ex⟩ := Set.eq_univ_iff_forall.mp e a; exact ⟨⟨x,hx⟩,ex⟩

theorem centerFree_prod [Finite A] [Finite B] {v : Op A m} {w : Op B m}
    (hv : SpecialWNU v) (hw : SpecialWNU w) (cv : CenterFree v) (cw : CenterFree w) :
    CenterFree (prodOp v w) := by
  intro U hc ⟨⟨a,b⟩,hu⟩
  apply Set.eq_univ_iff_forall.mpr; rintro ⟨c,d⟩
  have h (b : B) : AlgHom (singleAlg v) (singleAlg (prodOp v w)) (fun x => (x,b)) :=
    fun _ _ => Prod.ext rfl (hw.1.2.1 _).symm
  have g (c : A) : AlgHom (singleAlg w) (singleAlg (prodOp v w)) (fun x => (c,x)) :=
    fun _ _ => Prod.ext (hv.1.2.1 _).symm rfl
  have row := cv _ (central_preimage_meets hv (h b) hc ⟨a,hu⟩) ⟨a,hu⟩
  have hcb : (c,b) ∈ U := Set.eq_univ_iff_forall.mp row c
  exact Set.eq_univ_iff_forall.mp (cw _ (central_preimage_meets hw (g c) hc ⟨b,hcb⟩) ⟨b,hcb⟩) d

/-- The joint image of two PC coordinates survives a nonempty binary
absorbing or central restriction. A functional pair is determined by its
first coordinate. A full pair is itself a binary- and center-free product. -/
theorem strong_preserves_pc_pair [Finite X] [Fintype A] [Fintype B] [Nonempty B]
    {w : Op X m} {v : Op A m} {u : Op B m} {U : Set X} (h : AbsorberOrCenter w U) (ne : U.Nonempty)
    (hv : SpecialWNU v) (hu : SpecialWNU u) (cv : CenterFree v) (cu : CenterFree u)
    (bv : BinaryFree (singleAlg v)) (bu : BinaryFree (singleAlg u)) (pc : PolynomiallyComplete (singleAlg u))
    {f : X → A} {g : X → B} (hf : AlgHom (singleAlg w) (singleAlg v) f)
    (hg : AlgHom (singleAlg w) (singleAlg u) g) (of' : Function.Surjective f) (og : Function.Surjective g)
    (x : X) : ∃ z ∈ U, f z = f x ∧ g z = g x := by
  let R (a : A) (b : B) := ∃ y, f y = a ∧ g y = b
  have hr : Compatible (singleAlg v) (singleAlg u) R := by
    intro s a b h; choose y e d using h
    exact ⟨w y,(hf s y).trans (congrArg v (funext e)),(hg s y).trans (congrArg u (funext d))⟩
  have sd : Subdirect R := ⟨fun a => by obtain ⟨y,rfl⟩ := of' a; exact ⟨_,y,rfl,rfl⟩,
    fun b => by obtain ⟨y,rfl⟩ := og b; exact ⟨_,y,rfl,rfl⟩⟩
  rcases pc_subdirect_function_or_full hv hu cv bu pc hr sd with fn | full
  · obtain ⟨z,e⟩ := h.onto ne hv cv bv hf of' (f x)
    exact ⟨z.val,z.property,e,(fn _).unique ⟨z.val,e,rfl⟩ ⟨x,rfl,rfl⟩⟩
  · let k (z : X) := (f z,g z)
    have hk : AlgHom (singleAlg w) (singleAlg (prodOp v u)) k := fun s z => Prod.ext (hf s z) (hg s z)
    have ok : Function.Surjective k := by
      rintro ⟨a,b⟩; obtain ⟨y,ha,hb⟩ := full a b; exact ⟨y,Prod.ext ha hb⟩
    obtain ⟨z,e⟩ := h.onto ne (special_wnu_prod hv hu) (centerFree_prod hv hu cv cu)
      (binaryFree_prod hv.1.2.1 hu.1.2.1 bv bu) hk ok (k x)
    exact ⟨z.val,z.property,congrArg Prod.fst e,congrArg Prod.snd e⟩

end ZhukCSP
