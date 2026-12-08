import ZhukCSP.Interpretation
import Mathlib.SetTheory.Cardinal.Finite

namespace ZhukCSP

/-- Closure under positive-arity polymorphisms, with arbitrary finite coordinate labels. -/
def Invariant (T : Template S A) (R : (V → A) → Prop) :=
  ∀ {n : Nat}, 0 < n → ∀ f : Op A n, Poly T f →
    ∀ x : Fin n → V → A, (∀ i, R (x i)) → R (fun v => f (fun i => x i v))

private abbrev PowerFact (T : Template S A) (n : Nat) :=
  (r : S.Sym) × {v : Fin (S.ar r) → Tuple A n // ∀ i, T.rel r (fun j => v j i)}

/-- A witness assigns a value to every column of the evaluation table. The
predicate rows say exactly that this assignment is a polymorphism. -/
noncomputable def evaluationPP [Fintype A] [Fintype V] (T : Template S A)
    (x : Fin n → V → A) : PP S V := by
  classical
  exact { Aux := Tuple A n
          body := { Row := V ⊕ PowerFact T n
                    atom := fun row => match row with
                      | .inl j => .eq (.inl j) (.inr (fun i => x i j))
                      | .inr ⟨r,v,_⟩ => .rel r (Sum.inr ∘ v) } }

theorem evaluationPP_spec [Fintype A] [Fintype V] (T : Template S A)
    (x : Fin n → V → A) (y : V → A) :
    (evaluationPP T x).Holds T y ↔
      ∃ f : Op A n, Poly T f ∧ ∀ j, y j = f (fun i => x i j) := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f,fun r t ht => h (.inr ⟨r,fun j i => t i j, ht⟩),fun j => h (.inl j)⟩
  · rintro ⟨f,h,e⟩
    refine ⟨f, ?_⟩
    rintro (j | ⟨r,v,hv⟩)
    · exact e j
    · exact h r (fun i j => v j i) hv

theorem evaluationPP_size [Fintype A] [Fintype V] (T : Template S A)
    (x : Fin n → V → A) :
    Fintype.card (evaluationPP T x).Aux = Fintype.card A ^ n ∧
    Fintype.card (evaluationPP T x).body.Row ≤
      Fintype.card V + ∑ r : S.Sym, (Fintype.card A ^ n) ^ S.ar r := by
  classical
  constructor
  · change Fintype.card (Fin n → A) = _
    rw [Fintype.card_fun,Fintype.card_fin]
  · change Fintype.card (V ⊕ PowerFact T n) ≤ _
    rw [Fintype.card_sum, Fintype.card_sigma]
    apply Nat.add_le_add_left
    apply Finset.sum_le_sum
    intro r _
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Tuple])

/-- Geiger's construction uses |A|^|R| auxiliary variables, including columns
that coincide with free variables. Equalities attach each free variable to its column. -/
theorem finite_pol_inv_bounded [Fintype A] [Fintype V] (T : Template S A)
    {R : (V → A) → Prop} (ne : ∃ x, R x) (h : Invariant T R) :
    ∃ P : PP S V, (∀ y, R y ↔ P.Holds T y) ∧
      Fintype.card P.Aux = Fintype.card A ^ Nat.card {x // R x} ∧
      Fintype.card P.body.Row ≤ Fintype.card V +
        ∑ r : S.Sym, (Fintype.card A ^ Nat.card {x // R x}) ^ S.ar r := by
  classical
  let e := Fintype.equivFin {x // R x}
  let x i := (e.symm i).val
  have pos : 0 < Fintype.card {x // R x} := Fintype.card_pos_iff.mpr
    (let ⟨y,hy⟩ := ne; ⟨⟨y,hy⟩⟩)
  refine ⟨evaluationPP T x,fun y => ?_, by simpa only [Nat.card_eq_fintype_card] using evaluationPP_size T x⟩
  rw [evaluationPP_spec]
  constructor
  · intro hy
    let i := e ⟨y,hy⟩
    exact ⟨fun z => z i,poly_proj T i,fun j => by simp [x,i]⟩
  · rintro ⟨f,hf,he⟩
    exact (funext he) ▸ h pos f hf x (fun i => (e.symm i).property)

theorem finite_pol_inv [Fintype A] (T : Template S A) {R : Rel A k} (ne : ∃ x, R x) :
    PPDefinable T R ↔ Invariant T R := by
  constructor
  · rintro ⟨P,hP⟩ n _ f hf x hx
    exact (hP _).2 (hf.pp P x (fun i => (hP _).1 (hx i)))
  · intro h
    obtain ⟨P,hP,_⟩ := finite_pol_inv_bounded T ne h
    exact ⟨P,hP⟩

end ZhukCSP
