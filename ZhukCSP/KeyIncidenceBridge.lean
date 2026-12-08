import ZhukCSP.KeyAnchorRepairs

namespace ZhukCSP

namespace KeyBoundary

abbrev SortAt (A C B : Type) : Option Bool → Type
  | none => A
  | some false => C
  | some true => B

def tuple (a : A) (z : C) (b : B) : (i : Option Bool) → SortAt A C B i
  | none => a
  | some false => z
  | some true => b

def rows (U : A → C → B → Prop) : Set ((i : Option Bool) → SortAt A C B i) :=
  {t | U (t none) (t (some false)) (t (some true))}

/-- Align two one-coordinate repairs at a common key tuple. They have
identical middle coordinates, even if the initial witnesses did not. -/
theorem repaired_corner {U : A → C → B → Prop} {β} (key : KeyTuple (rows U) β)
    {a a' z b c t d d'} (okL : U a z b) (failL : ¬ U a' z b)
    (okR : U c t d) (failR : ¬ U c t d') :
    ∃ l r, U l (β (some false)) (β (some true)) ∧ U (β none) (β (some false)) r := by
  obtain ⟨x,hx,eqx⟩ := key.repairs_at none (x := tuple a z b) (y := tuple a' z b) okL failL (by
    intro j ne; cases j with | none => exact (ne rfl).elim | some j => cases j <;> rfl)
  obtain ⟨y,hy,eqy⟩ := key.repairs_at (some true) (x := tuple c t d) (y := tuple c t d') okR failR (by
    intro j ne; rcases j with _ | (_ | _) <;> first | rfl | exact (ne rfl).elim)
  change U (x none) (x (some false)) (x (some true)) at hx
  change U (y none) (y (some false)) (y (some true)) at hy
  rw [eqx (some false) (by decide),eqx (some true) (by decide)] at hx
  rw [eqy none (by decide),eqy (some false) (by decide)] at hy
  exact ⟨x none,y (some true),hx,hy⟩

end KeyBoundary

/-- Algebraic bridge step of 8.23. The only reduction-specific obligations
are the traces of the two shared-tail relations and a common lift of the
reduced middle coordinates. The conclusion uses the full parent projection. -/
theorem bridge_of_key_incidence_traces {M : Alg S A} {N : Alg S B} {K : Alg S C}
    {T : A → C → B → Prop} {U : A' → C' → B' → Prop} {θ : Congruence M} {φ : Congruence N}
    (cl : ∀ s x y z, (∀ i, T (x i) (y i) (z i)) → T (M.op s x) (K.op s y) (N.op s z))
    (ontoL : ∀ a, ∃ z b, T a z b) (ontoR : ∀ b, ∃ a z, T a z b)
    (stableL : ∀ {a b z d}, θ.r a b → T a z d → T b z d)
    (stableR : ∀ {a b c z}, φ.r a b → T c z a → T c z b)
    {l : A' → A} {f : C' → C} {r : B' → B} (lift : ∀ {a z b}, U a z b → T (l a) (f z) (r b))
    (traceL : ∀ a b, Shared (fun x (v : C × B) => T x v.1 v.2) (l a) (l b) →
      Shared (fun x (v : C' × B') => U x v.1 v.2) a b)
    (traceR : ∀ a b, Shared (fun x (v : A × C) => T v.1 v.2 x) (r a) (r b) →
      Shared (fun x (v : A' × C') => U v.1 v.2 x) a b)
    (rectL : RectangularAt (fun a (v : C' × B') => U a v.1 v.2))
    (rectR : RectangularAt (fun b (v : A' × C') => U v.1 v.2 b)) {β} (key : KeyTuple (KeyBoundary.rows U) β)
    {a a' z b c t d d'} (okL : U a z b) (failL : ¬ U a' z b) (starL : congruenceStar θ (l a) (l a'))
    (okR : U c t d) (failR : ¬ U c t d') (starR : congruenceStar φ (r d) (r d')) :
    ∃ F : Bridge θ φ, ∀ x y, F.rel (x,x) (y,y) ↔ ∃ v, T x v y := by
  have left := kernel_of_omitted_star (R := fun x (v : C × B) => T x v.1 v.2)
    (N := K.prod N) (fun s x v h => cl s x _ _ h)
    (fun x => by obtain ⟨z,b,h⟩ := ontoL x; exact ⟨(z,b),h⟩) (fun e h => stableL e h) starL (by
      intro h; obtain ⟨v,av,bv⟩ := traceL _ _ h; exact failL (rectL (y := (z,b)) bv av okL))
  have right := kernel_of_omitted_star (R := fun x (v : A × C) => T v.1 v.2 x)
    (N := M.prod K) (fun s x v h => cl s _ _ x h)
    (fun b => by obtain ⟨a,z,h⟩ := ontoR b; exact ⟨(a,z),h⟩) (fun e h => stableR e h) starR (by
      intro h; obtain ⟨v,av,bv⟩ := traceR _ _ h; exact failR (rectR (y := (c,t)) bv av okR))
  obtain ⟨v,y,hL,hR⟩ := KeyBoundary.repaired_corner key okL failL okR failR
  apply bridge_of_rectangular_corner cl left right ontoL ontoR
  refine ⟨l v,r (β (some true)),f (β (some false)),l (β none),r y,lift hL,lift hR,?_⟩
  intro mid
  obtain ⟨q,vq,aq⟩ := traceL v (β none) ⟨(f (β (some false)),r (β (some true))),lift hL,mid⟩
  exact key.1 (rectL (y := (β (some false),β (some true))) aq vq hL)

end ZhukCSP
