import ZhukCSP.Central

namespace ZhukCSP

variable {I : Type}

def IsPolynomial (M : Alg S A) (f : Op A k) :=
  ∃ t : Term S (Fin k ⊕ A), ∀ x, t.eval M (Sum.elim x id) = f x

abbrev UnaryPolynomial (M : Alg S A) (f : A → A) := IsPolynomial M (fun x : Tuple A 1 => f (x 0))
abbrev BinaryPolynomial (M : Alg S A) (f : A → A → A) :=
  IsPolynomial M (fun x : Tuple A 2 => f (x 0) (x 1))

def PowerClosed (M : Alg S A) (R : Set (I → A)) :=
  ∀ s (x : Fin (S.ar s) → I → A), (∀ j, x j ∈ R) → (fun i => M.op s (fun j => x j i)) ∈ R

theorem power_term {M : Alg S A} {R : Set (I → A)} (h : PowerClosed M R) (t : Term S X)
    {x : X → I → A} (hx : ∀ j, x j ∈ R) : (fun i => t.eval M (fun j => x j i)) ∈ R := by
  induction t with
  | var j => exact hx j
  | app s _ ih => exact h s _ ih

theorem polynomial_preserves_reflexive_power {M : Alg S A} {R : Set (I → A)}
    (h : PowerClosed M R) (diag : ∀ a, (fun _ => a) ∈ R) {f : Op A k} (p : IsPolynomial M f)
    (x : Fin k → I → A) (hx : ∀ j, x j ∈ R) : (fun i => f (fun j => x j i)) ∈ R := by
  obtain ⟨t,ht⟩ := p
  let rows : Fin k ⊕ A → I → A := Sum.elim x (fun a _ => a)
  have hm := power_term h t (x := rows) (fun j => by cases j <;> first | apply hx | apply diag)
  convert hm using 1
  funext i
  rw [← ht]
  apply congrArg (fun z => t.eval M z)
  funext j; cases j <;> rfl

/-- Zhuk 7.11. Enumerating the rows makes each position a column. Any assignment
constant on identical columns extends to an operation on the full set of columns. -/
theorem pc_diagonal_power [Finite A] [Nonempty A] [Finite I] {M : Alg S A}
    (pc : PolynomiallyComplete M) {R : Set (I → A)} (h : PowerClosed M R)
    (diag : ∀ a, (fun _ => a) ∈ R) (x : I → A) :
    x ∈ R ↔ ∀ i j, (∀ y ∈ R, y i = y j) → x i = x j := by
  classical
  constructor
  · exact fun hx i j hij => hij x hx
  · intro hx
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite I
    let _ := Fintype.ofFinite R
    let e := Fintype.equivFin R
    let rows (j : Fin (Fintype.card R)) := (e.symm j).val
    let col i := fun j => rows j i
    let f : Op A (Fintype.card R) := fun v => if h : ∃ i, col i = v then x h.choose
      else Classical.choice (inferInstance : Nonempty A)
    have ev (i : I) : f (col i) = x i := by
      have hi : ∃ j, col j = col i := ⟨i,rfl⟩
      rw [show f (col i) = x hi.choose from dite_eq_left hi]
      apply hx; intro y hy
      simpa [col,rows] using congrFun hi.choose_spec (e ⟨y,hy⟩)
    have hm := polynomial_preserves_reflexive_power h diag (pc _ f) rows
      (fun j => (e.symm j).property)
    exact (funext ev) ▸ hm

theorem pc_congruence_simple [Nonempty A] {M : Alg S A} (pc : PolynomiallyComplete M)
    (θ : Congruence M) : (∀ a b, θ.r a b → a = b) ∨ ∀ a b, θ.r a b := by
  classical
  by_cases h : ∀ a b, θ.r a b → a = b
  · exact Or.inl h
  · push Not at h
    obtain ⟨a,b,hab,hne⟩ := h
    right; intro c d
    let f : Op A 1 := fun x => if x 0 = a then c else d
    obtain ⟨t,ht⟩ := pc 1 f
    have hr := compatible_term θ.compat t (x := Sum.elim (fun _ => a) id)
      (y := Sum.elim (fun _ => b) id) (fun i => by cases i <;> first | exact hab | apply θ.refl)
    simpa [ht,f,Ne.symm hne] using hr

/-- Zhuk 7.12, with no completeness assumption on the right factor. -/
theorem pc_subdirect_fibers [Finite A] [Nonempty A] {M : Alg S A} {N : Alg S B}
    (pc : PolynomiallyComplete M) {R : A → B → Prop} (hr : Compatible M N R) (sd : Subdirect R) :
    (∀ b, ∃! a, R a b) ∨ ∃ b, ∀ a, R a b := by
  classical
  by_cases unique : ∀ b a c, R a b → R c b → a = c
  · exact Or.inl (fun b => (sd.2 b).imp (fun a ha => ⟨ha,fun c hc => unique b c a hc ha⟩))
  · push Not at unique
    obtain ⟨b,u,v,hu,hv,ne⟩ := unique
    let P : Set (A → A) := {x | ∃ y, ∀ i, R (x i) y}
    have closed : PowerClosed M P := by
      intro s x hx
      choose y hy using hx
      exact ⟨N.op s y,fun i => hr s _ _ (fun j => hy j i)⟩
    have diag (a : A) : (fun _ => a) ∈ P := by
      obtain ⟨y,hy⟩ := sd.1 a; exact ⟨y,fun _ => hy⟩
    right
    apply (pc_diagonal_power pc closed diag id).mpr
    intro i j same
    by_contra nij
    change i ≠ j at nij
    let x (a : A) := if a = i then u else v
    have hx : x ∈ P := ⟨b,fun a => by dsimp [x]; split <;> assumption⟩
    exact ne (by simpa [x,Ne.symm nij] using same x hx)

theorem polynomial_proj (M : Alg S A) (i : Fin k) : IsPolynomial M (fun x => x i) :=
  ⟨.var (.inl i),fun _ => rfl⟩

theorem polynomial_const (M : Alg S A) (a : A) (k : Nat) :
    IsPolynomial M (fun _ : Tuple A k => a) := ⟨.var (.inr a),fun _ => rfl⟩

theorem polynomial_basic (M : Alg S A) (s : S.Sym) : IsPolynomial M (M.op s) :=
  ⟨.app s (fun i => .var (.inl i)),fun _ => rfl⟩

theorem polynomial_comp {M : Alg S A} {f : Op A k} {g : Fin k → Op A n}
    (hf : IsPolynomial M f) (hg : ∀ i, IsPolynomial M (g i)) :
    IsPolynomial M (fun x => f (fun i => g i x)) := by
  obtain ⟨t,ht⟩ := hf; choose u hu using hg
  let σ : Fin k ⊕ A → Term S (Fin n ⊕ A) := Sum.elim u (fun a => .var (.inr a))
  refine ⟨t.subst σ,fun x => ?_⟩
  change _ = f (fun i => g i x)
  rw [Term.eval_subst,← ht]
  apply congrArg (fun z => t.eval M z); funext j
  cases j with
  | inl i => exact hu i x
  | inr a => rfl

def CenterFree [Finite A] (w : Op A m) := ∀ C : Set A, IsCentral w C → C.Nonempty → C = Set.univ

/-- Binary case of Lemma 7.13, allowing the first factor to be arbitrary. -/
theorem pc_subdirect_function_or_full [Fintype A] [Fintype B] [Nonempty B] {w : Op A m} {v : Op B m}
    (hw : SpecialWNU w) (hv : SpecialWNU v) (cf : CenterFree w) (bf : BinaryFree (singleAlg v))
    (pc : PolynomiallyComplete (singleAlg v)) {R : A → B → Prop}
    (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R) :
    (∀ a, ∃! b, R a b) ∨ ∀ a b, R a b := by
  rcases pc_subdirect_fibers (R := fun b a => R a b) pc (fun s x y h => hr s y x h) ⟨sd.2,sd.1⟩ with h | h
  · exact Or.inl h
  · have full := cf {a | ∀ b, R a b} ⟨hw,B,inferInstance,inferInstance,v,R,hv,sd,hr,bf,fun _ => Iff.rfl⟩ h
    exact Or.inr (fun a => (show a ∈ {a | ∀ b, R a b} from full.symm ▸ Set.mem_univ _))

theorem pc_binary_rectangularity [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {w : Op A m} {v : Op B m} (hw : SpecialWNU w) (hv : SpecialWNU v)
    (cw : CenterFree w) (cv : CenterFree v) (fw : BinaryFree (singleAlg w)) (fv : BinaryFree (singleAlg v))
    (pw : PolynomiallyComplete (singleAlg w)) (pv : PolynomiallyComplete (singleAlg v))
    {R : A → B → Prop} (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R) :
    (∃ e : A ≃ B, ∀ a b, R a b ↔ e a = b) ∨ ∀ a b, R a b := by
  classical
  rcases pc_subdirect_function_or_full hw hv cw fv pv hr sd with u | f
  · rcases pc_subdirect_function_or_full (R := fun b a => R a b) hv hw cv fw pw
        (fun s x y h => hr s y x h) ⟨sd.2,sd.1⟩ with v | f
    · let e : A ≃ B := {
        toFun := fun a => (u a).choose
        invFun := fun b => (v b).choose
        left_inv := fun a => ((v _).choose_spec.2 a (u a).choose_spec.1).symm
        right_inv := fun b => ((u _).choose_spec.2 b (v b).choose_spec.1).symm }
      exact Or.inl ⟨e,fun a b => ⟨fun h => ((u a).choose_spec.2 b h).symm,fun h => h ▸ (u a).choose_spec.1⟩⟩
    · exact Or.inr fun a b => f b a
  · exact Or.inr f

/-- Finite relational characterization of polynomial completeness. In the reverse
direction use the table of all k-ary polynomials, indexed by their inputs. The
projections distinguish distinct inputs, so diagonality forces every operation
to belong to the table. -/
theorem pc_iff_diagonal_powers [Fintype A] [Nonempty A] (M : Alg S A) :
    PolynomiallyComplete M ↔ ∀ (I : Type) [Fintype I] (R : Set (I → A)), PowerClosed M R →
      (∀ a, (fun _ => a) ∈ R) → ∀ x, (∀ i j, (∀ y ∈ R, y i = y j) → x i = x j) → x ∈ R := by
  constructor
  · exact fun pc _ _ R h hd x hx => (pc_diagonal_power pc h hd x).mpr hx
  · intro h k f
    classical
    let R : Set (Tuple A k → A) := {g | IsPolynomial M g}
    apply h (Tuple A k) R (fun s y hy => polynomial_comp (polynomial_basic M s) hy)
      (fun a => polynomial_const M a k) f
    intro x y he
    exact congrArg f (funext (fun i => he _ (polynomial_proj M i)))

end ZhukCSP
