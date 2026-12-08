import ZhukCSP.PCStrategyPairs
import Mathlib.Tactic.FinCases

namespace ZhukCSP

/-- Three prescribed binary margins suffice on a subdirect third power
of an eligible PC algebra. -/
theorem pc_triple_corners [Fintype A] [Nonempty A] {w : Op A m} (hw : SpecialWNU w)
    (cf : CenterFree w) (bf : BinaryFree (singleAlg w)) (pc : PolynomiallyComplete (singleAlg w))
    {R : A → A → A → Prop} (cl : TripleCompatible w w w R)
    (sd₀ : ∀ a, ∃ b c, R a b c) (sd₁ : ∀ b, ∃ a c, R a b c) (sd₂ : ∀ c, ∃ a b, R a b c)
    {a b c x y z : A} (ab : R a b z) (ac : R a y c) (bc : R x b c) : R a b c := by
  let T : Set (Fin 3 → A) := {p | R (p 0) (p 1) (p 2)}
  have closed : IsSubuniverse (singleAlg (piOp (fun _ : Fin 3 => w))) T := fun _ _ h => cl _ _ _ h
  have sd (i : Fin 3) (d : A) : ∃ p ∈ T, p i = d := by
    fin_cases i
    · obtain ⟨b,c,h⟩ := sd₀ d; exact ⟨![d,b,c],h,rfl⟩
    · obtain ⟨a,c,h⟩ := sd₁ d; exact ⟨![a,d,c],h,rfl⟩
    · obtain ⟨a,b,h⟩ := sd₂ d; exact ⟨![a,b,d],h,rfl⟩
  apply (pc_subdirect_decomposition (fun _ => hw) (fun _ => cf) (fun _ => bf) (fun _ _ _ => Or.inl pc)
    closed ⟨![a,b,z],ab⟩ sd ![a,b,c]).mpr
  intro i j; fin_cases i <;> fin_cases j <;> first
    | exact ⟨![a,b,z],ab,rfl,rfl⟩
    | exact ⟨![a,y,c],ac,rfl,rfl⟩
    | exact ⟨![x,b,c],bc,rfl,rfl⟩

/-- Map both endpoints to the same PC quotient. Either one quotient
coordinate determines the color on old diagonals, or all colors occur
inside the square of a single quotient class. -/
theorem pc_quotient_diagonal [Fintype A] [Nonempty A] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (cf : CenterFree w) (bf : BinaryFree (singleAlg w))
    (pc : PolynomiallyComplete (singleAlg w)) {R : A → B → B → Prop} (cl : TripleCompatible w v v R)
    (all : ∀ a, ∃ b c, R a b c) (diag : ∀ b, ∃ a, R a b b) {g : B → A}
    (hg : AlgHom (singleAlg v) (singleAlg w) g) (onto : Function.Surjective g) :
    (∀ a, ∃ b, R a b b) ∨ ∃ e, ∀ a, ∃ b c, g b = e ∧ g c = e ∧ R a b c := by
  let Q (a x y : A) := ∃ b c, g b = x ∧ g c = y ∧ R a b c
  have closed : TripleCompatible w w w Q := by
    intro a x y h; choose b c l r rows using h
    exact ⟨v b,v c,(hg () b).trans (congrArg w (funext l)),(hg () c).trans (congrArg w (funext r)),cl _ _ _ rows⟩
  have colors (a) : ∃ e f, Q a e f := by obtain ⟨b,c,h⟩ := all a; exact ⟨_,_,b,c,rfl,rfl,h⟩
  have loops (e) : ∃ a, Q a e e := by
    obtain ⟨b,h⟩ := onto e; obtain ⟨a,k⟩ := diag b; exact ⟨a,b,b,h,h,k⟩
  let L (e a : A) := ∃ f, Q a e f
  let H (e a : A) := ∃ f, Q a f e
  have lc : Compatible (singleAlg w) (singleAlg w) L := by
    intro _ e a h; choose f t using h; exact ⟨w f,closed a e f t⟩
  have hc : Compatible (singleAlg w) (singleAlg w) H := by
    intro _ e a h; choose f t using h; exact ⟨w f,closed a f e t⟩
  have dl (e) := (loops e).imp (fun _ h => (show L e _ from ⟨e,h⟩))
  have dh (e) := (loops e).imp (fun _ h => (show H e _ from ⟨e,h⟩))
  rcases pc_subdirect_function_or_full hw hw cf bf pc lc ⟨dl,colors⟩ with fn | fullL
  · left; intro a; obtain ⟨b,c,h⟩ := all a; obtain ⟨d,hd⟩ := diag b
    have eqn := (fn (g b)).unique (y₁ := a) (y₂ := d) ⟨_,b,c,rfl,rfl,h⟩ ⟨_,b,b,rfl,rfl,hd⟩
    exact ⟨b,eqn ▸ hd⟩
  have sdH : Subdirect H := ⟨dh,fun a => by obtain ⟨x,y,h⟩ := colors a; exact ⟨y,x,h⟩⟩
  rcases pc_subdirect_function_or_full hw hw cf bf pc hc sdH with fn | fullH
  · left; intro a; obtain ⟨b,c,h⟩ := all a; obtain ⟨d,hd⟩ := diag c
    have eqn := (fn (g c)).unique (y₁ := a) (y₂ := d) ⟨_,b,c,rfl,rfl,h⟩ ⟨_,c,c,rfl,rfl,hd⟩
    exact ⟨c,eqn ▸ hd⟩
  let e : A := Classical.choice inferInstance
  right; refine ⟨e,fun a => ?_⟩
  obtain ⟨x,hx⟩ := loops e
  obtain ⟨y,hy⟩ := fullH e a
  obtain ⟨z,hz⟩ := fullL e a
  exact pc_triple_corners hw cf bf pc closed colors (fun d => (loops d).imp (fun _ h => ⟨d,h⟩))
    (fun d => (loops d).imp (fun _ h => ⟨d,h⟩)) hz hy hx

end ZhukCSP
