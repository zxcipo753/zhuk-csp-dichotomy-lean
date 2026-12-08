import ZhukCSP.EssentialQuasigroup

namespace ZhukCSP

/-- Translations in a compatible quasigroup commute with the idempotent operation.
Using their inverses gives a compatible loop on the same carrier. -/
theorem LatinWitness.loop [Nonempty A] {w : Op A m} (h : LatinWitness w) (idem : Idempotent w) :
    ∃ (z : A) (mul : A → A → A), (∀ a, mul z a = a) ∧ (∀ a, mul a z = a) ∧
      (∀ b, Function.Surjective (fun a => mul a b)) ∧
      ∀ x y, w (fun i => mul (x i) (y i)) = mul (w x) (w y) := by
  classical
  let q (a b : A) := (h.output a b).choose
  have isq (a b) : h.rel a b (q a b) := (h.output a b).choose_spec.1
  have law (x y : Tuple A m) : w (fun i => q (x i) (y i)) = q (w x) (w y) :=
    (h.output _ _).unique (h.compat x y _ (fun i => isq _ _)) (isq _ _)
  have lb (a : A) : Function.Bijective (q a) := by
    constructor
    · intro b c e; exact (h.right a (q a c)).unique (e ▸ isq a b) (isq a c)
    · intro c; obtain ⟨b,hb,_⟩ := h.right a c; exact ⟨b,(h.output a b).unique (isq a b) hb⟩
  have rb (b : A) : Function.Bijective (fun a => q a b) := by
    constructor
    · intro a c e; change q a b = q c b at e; exact (h.left b (q c b)).unique (e ▸ isq a b) (isq c b)
    · intro c; obtain ⟨a,ha,_⟩ := h.left b c; exact ⟨a,(h.output a b).unique (isq a b) ha⟩
  let d := Classical.choice (inferInstance : Nonempty A)
  let L := Equiv.ofBijective _ (lb d)
  let T := Equiv.ofBijective _ (rb d)
  let z := q d d
  let mul (a b : A) := q (T.symm a) (L.symm b)
  have back (E : A ≃ A) (he : ∀ x, w (E ∘ x) = E (w x)) (x : Tuple A m) :
      w (E.symm ∘ x) = E.symm (w x) := by
    apply E.injective; rw [← he,E.apply_symm_apply]
    exact congrArg w (funext (fun j => E.apply_symm_apply (x j)))
  have ll (x : Tuple A m) : w (L.symm ∘ x) = L.symm (w x) := back L (fun y => by
    change w (fun i => q d (y i)) = q d (w y)
    simpa only [idem d] using law (fun _ => d) y) x
  have tt (x : Tuple A m) : w (T.symm ∘ x) = T.symm (w x) := back T (fun y => by
    change w (fun i => q (y i) d) = q (w y) d
    simpa only [idem d] using law y (fun _ => d)) x
  refine ⟨z,mul,fun a => ?_,fun a => ?_,fun b => (rb _).surjective.comp T.symm.surjective,fun x y => ?_⟩
  · change q (T.symm (T d)) (L.symm a) = a; rw [T.symm_apply_apply]; exact L.apply_symm_apply a
  · change q (T.symm a) (L.symm (L d)) = a; rw [L.symm_apply_apply]; exact T.apply_symm_apply a
  · exact (law (T.symm ∘ x) (L.symm ∘ y)).trans (congrArg₂ q (tt x) (ll y))

/-- In a loop, isolated inputs determine a homomorphism from its power.
The special WNU equations force each isolated input to act identically.
The two-coordinate restriction is then the loop law and satisfies interchange. -/
theorem medial_of_special_loop {w : Op A m} (hw : SpecialWNU w)
    (z : A) (mul : A → A → A) (left : ∀ a, mul z a = a) (right : ∀ a, mul a z = a)
    (hom : ∀ x y, w (fun i => mul (x i) (y i)) = mul (w x) (w y)) :
    ∀ a b c d, mul (mul a b) (mul c d) = mul (mul a c) (mul b d) := by
  classical
  let i : Fin m := ⟨0,by have := hw.1.1; omega⟩
  let j : Fin m := ⟨1,by have := hw.1.1; omega⟩
  have ne : i ≠ j := by simp [i,j]
  let L (x : A) := w (spike i z x)
  have Lhom (a b) : L (mul a b) = mul (L a) (L b) := by
    rw [← hom]; apply congrArg w; funext k; by_cases e : k=i <;> simp [spike,e,left]
  have fixedSpike (k : Fin m) (a : A) : L (w (spike k z a)) = w (spike k z a) := by
    rw [hw.1.2.2 z a k i]; exact hw.2 z a i
  have fixed (a : A) : L a = a := by
    let vals (s : Finset (Fin m)) (k : Fin m) := if k ∈ s then a else z
    have grow (s : Finset (Fin m)) : L (w (vals s)) = w (vals s) := by
      induction s using Finset.induction_on with
      | empty =>
        have e : vals ∅ = fun _ => z := by funext k; simp [vals]
        have q : spike i z z = fun _ => z := by funext k; simp [spike]
        rw [e,hw.1.2.1 z]; exact (congrArg w q).trans (hw.1.2.1 z)
      | insert k s hk ih =>
        have e : vals (insert k s) = fun l => mul (vals s l) (spike k z a l) := by
          funext l; by_cases eqn : l=k
          · subst l; simp [vals,spike,hk,left]
          · simp [vals,spike,eqn,right]
        rw [e,hom,Lhom,ih,fixedSpike]
    have e : vals Finset.univ = fun _ => a := by funext k; simp [vals]
    simpa only [e,hw.1.2.1 a] using grow Finset.univ
  let two (a b : A) (k : Fin m) := if k=i then a else if k=j then b else z
  have eval (a b) : w (two a b) = mul a b := by
    have e : two a b = fun k => mul (spike i z a k) (spike j z b k) := by
      funext k; by_cases h : k=i
      · subst k; simp [two,spike,ne,right]
      · by_cases g : k=j <;> simp [two,spike,h,g,ne.symm,left]
    rw [e,hom,hw.1.2.2 z b j i]; exact congrArg₂ mul (fixed a) (fixed b)
  intro a b c d
  have e : (fun k => mul (two a b k) (two c d k)) = two (mul a c) (mul b d) := by
    funext k; by_cases h : k=i <;> by_cases g : k=j <;> simp [two,h,g,ne.symm,left]
  rw [← eval a b,← eval c d,← hom,e,eval]

/-- A compatible Latin operation yields a genuine additive commutative group,
then a nontrivial prime-order sum quotient by the affine classification. -/
theorem primeAffineFactor_of_latin [Fintype A] [Nontrivial A] {w : Op A m}
    (hw : SpecialWNU w) (h : LatinWitness w) : PrimeAffineFactor w := by
  classical
  obtain ⟨z,mul,left,right,onto,hom⟩ := h.loop hw.1.2.1
  have med := medial_of_special_loop hw z mul left right hom
  let _ : Zero A := ⟨z⟩
  let _ : Add A := ⟨mul⟩
  let _ : Neg A := ⟨fun a => (onto a z).choose⟩
  let _ : AddCommGroup A := {
    add_assoc := fun a b c => (show mul (mul a b) c = mul a (mul b c) by simpa only [left,right] using med a b z c)
    zero_add := left, add_zero := right
    add_comm := fun a b => (show mul a b = mul b a by simpa only [left,right] using med z a b z)
    neg_add_cancel := fun a => (onto a z).choose_spec
    nsmul := nsmulRec, zsmul := zsmulRec }
  let F : (Tuple A m) →+ A := {toFun := w, map_zero' := hw.1.2.1 z, map_add' := hom}
  apply primeAffineFactor_of_parallelogram hw
  intro x hx
  let col (j : Fin 4) := fun i => x i j
  have e : col 0 - col 1 + col 2 = col 3 := funext hx
  change F (col 0) - F (col 1) + F (col 2) = F (col 3)
  rw [← map_sub,← map_add,e]

end ZhukCSP
