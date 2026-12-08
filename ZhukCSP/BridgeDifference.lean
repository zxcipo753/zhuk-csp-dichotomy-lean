import ZhukCSP.BridgeSupport

namespace ZhukCSP

structure DifferenceLabel (w : Op A m) (E : A → A → Prop) (p : Nat) where
  rel : A → A → ZMod p → Prop
  closed : ∀ x y z, (∀ i, rel (x i) (y i) (z i)) → rel (w x) (w y) (sumOp m z)
  projection : ∀ a b, (∃ z, rel a b z) ↔ E a b
  detects : ∀ {a b z}, rel a b z → (a = b ↔ z = 0)

/-- Transport prime-field differences on the minimal core back along the
bridge. Minimality forces its binary projection to recover the full support
of the original bridge. -/
theorem difference_label_of_bridge [Fintype A] {w : Op A m} (hw : SpecialWNU w)
    {E : A → A → Prop} (e : MinimalReflexive w E) (F : DiagonalBridge w E) :
    ∃ (p : Nat) (_ : p.Prime), Idempotent (sumOp (K := ZMod p) m) ∧
      Nonempty (DifferenceLabel w E p) := by
  obtain ⟨U,cl,Q,hQ,le,p,hp,f,law⟩ := exists_prime_bridge_core hw e F
  let Z (a b : A) (z : ZMod p) := E a b ∧ ∃ c d : U, Q c d ∧ F.rel a b c.val d.val ∧ f d - f c = z
  have compat (x y : Tuple A m) (z : Tuple (ZMod p) m) (h : ∀ i, Z (x i) (y i) (z i)) :
      Z (w x) (w y) (sumOp m z) := by
    choose c d hcd hF hz using fun i => (h i).2
    refine ⟨e.closed () x y (fun i => (h i).1),subOp cl c,subOp cl d,hQ.closed () c d hcd,
      F.closed x y _ _ hF,?_⟩
    rw [law,law,← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun i _ => hz i)
  obtain ⟨c,d,hcd,cd⟩ := hQ.proper
  have project : ∀ a b, E a b → ∃ z, Z a b z := by
    apply e.minimal (fun a b => ∃ z, Z a b z)
    · intro s x y h; choose z hz using h; exact ⟨_,compat x y z hz⟩
    · intro a; exact ⟨_,e.refl a,c,c,hQ.refl c,F.diag a c.val,rfl⟩
    · exact fun _ _ ⟨_,h⟩ => h.1
    · have ed := le c d hcd
      exact ⟨c.val,d.val,⟨_,ed,c,d,hcd,F.identical ed,rfl⟩,fun g => cd (Subtype.ext g)⟩
  refine ⟨p,hp,?_,⟨⟨Z,compat,fun a b => ⟨fun ⟨_,h⟩ => h.1,project a b⟩,?_⟩⟩⟩
  · intro z; obtain ⟨a,rfl⟩ := f.surjective z
    exact (law _).symm.trans (congrArg f ((special_wnu_subOp hw cl).1.2.1 a))
  · rintro a b z ⟨_,x,y,_,g,rfl⟩
    rw [sub_eq_zero]; exact (F.detects g).trans (Subtype.ext_iff.symm.trans
      ⟨fun h => congrArg f h.symm,fun h => (f.injective h).symm⟩)

end ZhukCSP
