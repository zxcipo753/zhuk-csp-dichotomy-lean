import ZhukCSP.StrongSubalgebras

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- On a binary-absorption-free two-element carrier, interchanging the
two elements commutes with the basic operation. Otherwise a binary minor
is constant on the two off-diagonal inputs and absorbs its value. -/
theorem two_point_swap (a b : X) (different : a ≠ b) (two : ∀ z : X, z=a ∨ z=b)
    (free : BinaryFree (algebra X)) :
    ∃ f : X ≃ X, f a = b ∧ X.Hom X f := by
  classical
  let f := Equiv.swap a b
  have fa : f a = b := Equiv.swap_apply_left ..
  have fb : f b = a := Equiv.swap_apply_right ..
  have comp (x : Fin (m+2) → X) : X.op x ≠ X.op (f ∘ x) := by
    intro same
    let z := X.op x
    let t : Term (oneOpSig (m+2)) (Fin 2) :=
      .app () (fun i => .var (if x i=a then 0 else 1))
    have ev (y : Fin 2 → X) : t.eval (algebra X) y = X.op (fun i => if x i=a then y 0 else y 1) := by
      apply congrArg X.op; funext i; by_cases e : x i=a <;> simp [Term.eval,e]
    have diag (u : X) : X.op (fun _ => u)=u := X.special.1.2.1 u
    have ab : BinaryAbsorbs (algebra X) {z} := by
      refine ⟨by decide,Set.subset_univ _,fun _ y hy => (congrArg X.op (funext hy)).trans (diag z),
        fun _ _ _ => trivial,t,?_⟩
      intro y j _ near
      change t.eval (algebra X) y = z
      rw [ev]
      by_cases e : y 0 = y 1
      · have mem : y 0 = z := by
          fin_cases j
          · exact e.trans (near 1 (by decide))
          · exact near 0 (by decide)
        exact (congrArg X.op (funext fun i => by simp [mem,e.symm.trans mem])).trans (diag z)
      rcases two (y 0) with l | l <;> rcases two (y 1) with r | r
      · exact (e (l.trans r.symm)).elim
      · apply congrArg X.op; funext i; rcases two (x i) with h | h <;> simp [h,l,r,different.symm]
      · apply Eq.trans _ same.symm; apply congrArg X.op; funext i
        rcases two (x i) with h | h <;> simp [h,l,r,Function.comp_apply,fa,fb,different.symm]
      · exact (e (l.trans r.symm)).elim
    have all := Set.eq_univ_iff_forall.mp (free {z} ab ⟨z,rfl⟩)
    exact different ((all a).trans (all b).symm)
  refine ⟨f,fa,fun _ x => ?_⟩
  change f (X.op x) = X.op (f ∘ x)
  rcases two (X.op x) with h | h <;> rcases two (X.op (f ∘ x)) with k | k
  · exact (comp x (h.trans k.symm)).elim
  · exact (congrArg f h).trans (fa.trans k.symm)
  · exact (congrArg f h).trans (fb.trans k.symm)
  · exact (comp x (h.trans k.symm)).elim

/-- On a carrier of size at most two, every value is a central pin if
there is any proper geometric center and no proper binary absorber. -/
theorem two_point_central_pin (small : Fintype.card X ≤ 2) (free : BinaryFree (algebra X)) (q : X) :
    BACFree X ∨ Central (algebra X) {q} := by
  classical
  by_cases cf : ∀ C : Set X, Central (algebra X) C → C.Nonempty → C=Set.univ
  · exact Or.inl ⟨free,cf⟩
  obtain ⟨C,k⟩ := Classical.not_forall.mp cf
  obtain ⟨cen,k⟩ := not_imp.mp k
  obtain ⟨⟨a,ha⟩,proper⟩ := not_imp.mp k
  obtain ⟨b,miss⟩ := Classical.not_forall.mp (fun all => proper (Set.eq_univ_iff_forall.mpr all))
  have ne : a≠b := fun e => miss (e ▸ ha)
  have two (z : X) : z=a ∨ z=b := by
    by_contra! out
    exact (Nat.not_lt.mpr small) (Fintype.two_lt_card_iff.mpr ⟨z,a,b,out.1,out.2,ne⟩)
  have eqn : C={a} := Set.ext (fun z => ⟨fun hz => (two z).resolve_right (fun e => miss (e ▸ hz)),
    fun (e : z=a) => e ▸ ha⟩)
  rw [eqn] at cen
  rcases two q with h | h
  · exact Or.inr (h ▸ cen)
  obtain ⟨f,fa,hom⟩ := two_point_swap a b ne two free
  have img := central_image hom f.surjective (fun _ => X.special.1.2.1) cen
  rw [Set.image_singleton,fa,← h] at img
  exact Or.inr img

end ZhukCSP.Simplified
