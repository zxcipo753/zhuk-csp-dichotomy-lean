import ZhukCSP.LinkedQuotients
import Mathlib.Tactic.FinCases

namespace ZhukCSP

/-- A compatible ternary relation whose three binary projections are full and
in which either two entries uniquely determine the remaining entry. -/
structure LatinWitness (w : Op A m) where
  rel : A → A → A → Prop
  compat : TripleCompatible w w w rel
  output : ∀ a b, ∃! c, rel a b c
  left : ∀ b c, ∃! a, rel a b c
  right : ∀ a c, ∃! b, rel a b c

theorem latin_of_pairwise_full [Fintype A] [Nonempty A] {w : Op A m} (hw : SpecialWNU w)
    (bf : BinaryFree (singleAlg w)) (cf : CenterFree w) (simple : IsSimpleAlg (singleAlg w))
    {R : A → A → A → Prop} (hr : TripleCompatible w w w R)
    (ab : ∀ a b, ∃ c, R a b c) (bc : ∀ b c, ∃ a, R a b c) (ac : ∀ a c, ∃ b, R a b c)
    (miss : ¬ ∀ a b c, R a b c) : Nonempty (LatinWitness w) := by
  have unique (P : A → A → A → Prop) (hp : TripleCompatible w w w P)
      (pairs : ∀ a b, ∃ c, P a b c) (ends : ∀ c, ∃ a b, P a b c) (no : ¬ ∀ a b c, P a b c) :
      ∀ a b, ∃! c, P a b c := by
    let Q (c : A) (x : Tuple A 2) := P (x 0) (x 1) c
    have hq : Compatible (singleAlg w) (singleAlg (piOp (fun _ : Fin 2 => w))) Q :=
      fun _ x y h => hp _ _ _ h
    have sd : Subdirect Q := ⟨fun c => by obtain ⟨a,b,h⟩ := ends c; exact ⟨![a,b],h⟩,fun x => pairs _ _⟩
    have u := (simple_fiber_dichotomy hw (special_wnu_pi (fun _ => hw)) bf cf
      (centerFree_pi (fun _ => hw) (fun _ => cf)) simple hq sd).resolve_right
      (fun h => no (fun a b c => h c ![a,b]))
    exact fun a b => u ![a,b]
  let d := Classical.choice (inferInstance : Nonempty A)
  exact ⟨⟨R,hr,unique R hr ab (fun c => (bc d c).imp (fun _ h => ⟨d,h⟩)) miss,
    unique (fun b c a => R a b c) (fun x y z h => hr z x y h) bc
      (fun a => ⟨d,ab a d⟩) (fun h => miss (fun a b c => h b c a)),
    unique (fun a c b => R a b c) (fun x y z h => hr x z y h) ac
      (fun b => ⟨d,ab d b⟩) (fun h => miss (fun a b c => h a c b))⟩⟩

/-- Minimize a set of coordinates on which projection is not full, then fix all
but three coordinates of a missing tuple. Every two-coordinate assignment in the
remaining relation extends, because it specifies a proper subset of the minimum. -/
theorem slice_essential_triple [Fintype X] [Nonempty A] {w : Op A m} (idem : Idempotent w)
    {R : Set (X → A)} (closed : PowerClosed (singleAlg w) R) (diag : ∀ a, (fun _ => a) ∈ R)
    (pair : ∀ i j : X, i ≠ j → ∀ a b, ∃ z ∈ R, z i = a ∧ z j = b)
    (missing : ∃ x, x ∉ R) : ∃ P : A → A → A → Prop, TripleCompatible w w w P ∧
      (∀ a b, ∃ c, P a b c) ∧ (∀ b c, ∃ a, P a b c) ∧ (∀ a c, ∃ b, P a b c) ∧ ¬ ∀ a b c, P a b c := by
  classical
  let Bad (F : Finset X) := ∃ x : X → A, ¬ ∃ t ∈ R, ∀ i ∈ F, t i = x i
  have start : Bad Finset.univ := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x,fun ⟨t,ht,h⟩ => hx ((funext (fun i => h i (Finset.mem_univ _))) ▸ ht)⟩
  let B := {F : Finset X // Bad F}
  have : Nonempty B := ⟨⟨_,start⟩⟩
  obtain ⟨⟨F,hF⟩,min⟩ := Finite.exists_min (fun z : B => z.val.card)
  obtain ⟨x,hx⟩ := hF
  have extendErase (i : X) (hi : i ∈ F) (y : X → A) : ∃ z ∈ R, ∀ j ∈ F.erase i, z j = y j := by
    by_contra hn
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hi)) (min ⟨_,y,hn⟩)
  have ne : F.Nonempty := by
    by_contra! no; apply hx; exact ⟨_,diag (Classical.choice inferInstance),by simp [no]⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨j,hj,ji⟩ : ∃ j ∈ F, j ≠ i := by
    by_contra! h; exact hx ⟨_,diag (x i),fun k hk => congrArg x (h k hk).symm⟩
  obtain ⟨k,hk,ki,kj⟩ : ∃ k ∈ F, k ≠ i ∧ k ≠ j := by
    by_contra! h
    obtain ⟨z,hz,a,b⟩ := pair i j ji.symm (x i) (x j)
    apply hx; refine ⟨z,hz,fun l hl => ?_⟩
    by_cases e : l=i
    · subst l; exact a
    · rw [h l hl e]; exact b
  let P (a b c : A) := ∃ z ∈ R, z i = a ∧ z j = b ∧ z k = c ∧
    ∀ l ∈ F, l ≠ i → l ≠ j → l ≠ k → z l = x l
  let fill (a b c : A) := Function.update (Function.update (Function.update x i a) j b) k c
  have rest {a b c} {e} {z : X → A} (h : ∀ l ∈ F.erase e, z l = fill a b c l)
      (E : e = i ∨ e = j ∨ e = k) (l) (hl : l ∈ F) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) : z l = x l := by
    have le : l ≠ e := by rcases E with rfl | rfl | rfl <;> assumption
    simpa [fill,Function.update_of_ne,li,lj,lk] using h l (Finset.mem_erase.mpr ⟨le,hl⟩)
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro a b c h; choose z hz hi hj hk hrest using h
    exact ⟨_,closed () z hz,congrArg w (funext hi),congrArg w (funext hj),congrArg w (funext hk),
      fun l hl li lj lk => (congrArg w (funext (fun t => hrest t l hl li lj lk))).trans (idem _)⟩
  · intro a b; obtain ⟨z,hz,h⟩ := extendErase k hk (fill a b (x k))
    exact ⟨_,z,hz,by simpa [fill,Function.update_of_ne,ki.symm,ji.symm] using h i (Finset.mem_erase.mpr ⟨ki.symm,hi⟩),
      by simpa [fill,Function.update_of_ne,kj.symm] using h j (Finset.mem_erase.mpr ⟨kj.symm,hj⟩),
      rfl,rest h (Or.inr (Or.inr rfl))⟩
  · intro b c; obtain ⟨z,hz,h⟩ := extendErase i hi (fill (x i) b c)
    exact ⟨_,z,hz,rfl,by simpa [fill,Function.update_of_ne,kj.symm] using h j (Finset.mem_erase.mpr ⟨ji,hj⟩),
      by simpa [fill] using h k (Finset.mem_erase.mpr ⟨ki,hk⟩),rest h (Or.inl rfl)⟩
  · intro a c; obtain ⟨z,hz,h⟩ := extendErase j hj (fill a (x j) c)
    exact ⟨_,z,hz,by simpa [fill,Function.update_of_ne,ki.symm,ji.symm] using h i (Finset.mem_erase.mpr ⟨ji.symm,hi⟩),
      rfl,by simpa [fill] using h k (Finset.mem_erase.mpr ⟨kj,hk⟩),rest h (Or.inr (Or.inl rfl))⟩
  · intro full; obtain ⟨z,hz,a,b,c,h⟩ := full (x i) (x j) (x k)
    apply hx; refine ⟨z,hz,fun l hl => ?_⟩
    by_cases li : l=i; · subst l; exact a
    by_cases lj : l=j; · subst l; exact b
    by_cases lk : l=k; · subst l; exact c
    exact h l hl li lj lk

/-- The table of all k-ary polynomials is a reflexive compatible power. Distinct
inputs are separated by a projection. Simplicity and the two exclusions make
every binary projection full, leaving a Latin obstruction to completeness. -/
theorem pc_or_latin [Fintype A] [Nonempty A] {w : Op A m} (hw : SpecialWNU w)
    (bf : BinaryFree (singleAlg w)) (cf : CenterFree w) (simple : IsSimpleAlg (singleAlg w)) :
    PolynomiallyComplete (singleAlg w) ∨ Nonempty (LatinWitness w) := by
  classical
  by_cases pc : PolynomiallyComplete (singleAlg w)
  · exact Or.inl pc
  · right
    change ¬ ∀ k (f : Op A k), IsPolynomial (singleAlg w) f at pc
    push Not at pc; obtain ⟨k,f,hf⟩ := pc
    let M := singleAlg w
    let R : Set (Tuple A k → A) := {g | IsPolynomial M g}
    have cl : PowerClosed M R := fun s y hy => polynomial_comp (polynomial_basic M s) hy
    have diag (a : A) : (fun _ => a) ∈ R := polynomial_const M _ _
    have pair (i j : Tuple A k) (ne : i ≠ j) : ∀ a b, ∃ z ∈ R, z i = a ∧ z j = b := by
      let Q (a b : A) := ∃ z ∈ R, z i = a ∧ z j = b
      have hq : Compatible M M Q := by
        intro s x y h; choose z hz hx hy using h
        exact ⟨_,cl s z hz,congrArg w (funext hx),congrArg w (funext hy)⟩
      have refl (a : A) : Q a a := ⟨_,diag a,rfl,rfl⟩
      rcases simple_fiber_dichotomy hw hw bf cf cf simple hq ⟨fun a => ⟨a,refl a⟩,fun a => ⟨a,refl a⟩⟩ with u | full
      · exact (ne (funext (fun l => (u (j l)).unique ⟨_,polynomial_proj M l,rfl,rfl⟩ (refl _)))).elim
      · exact full
    obtain ⟨P,hP,ab,bc,ac,miss⟩ := slice_essential_triple hw.1.2.1 cl diag pair ⟨f,hf⟩
    exact latin_of_pairwise_full hw bf cf simple hP ab bc ac miss

end ZhukCSP
