import ZhukCSP.Interpretation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Sigma
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace ZhukCSP

def induced (T : Template S A) (D : Finset A) : Template S D :=
  ⟨fun r t => T.rel r (Subtype.val ∘ t)⟩

theorem induced_inclusion (T : Template S A) (D : Finset A) :
    Hom (induced T D) T Subtype.val := fun _ _ h => h

def IsCore (T : Template S A) := ∀ f : A → A, Hom T T f → Function.Injective f

theorem Hom.iterate {T : Template S A} {f : A → A} (h : Hom T T f) (n : Nat) :
    Hom T T f^[n] := by
  induction n with
  | zero => exact Hom.ident T
  | succ n ih => exact ih.comp h

theorem core_inverse [Fintype A] {T : Template S A} (core : IsCore T)
    {f : A → A} (hf : Hom T T f) :
    ∃ g : A → A, Hom T T g ∧ Function.LeftInverse g f := by
  have he := Function.injective_iff_iterate_factorial_card_eq_id.mp (core f hf)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.factorial_ne_zero (Fintype.card A))
  rw [hm] at he
  exact ⟨f^[m], hf.iterate m, fun x => congrFun he x⟩

/-- Minimize among induced substructures admitting a homomorphism from the template.
A missing value of an endomorphism would give a smaller such substructure. -/
theorem exists_core_retract [Fintype A] (T : Template S A) :
    ∃ D : Finset A, IsCore (induced T D) ∧
      ∃ r : A → D, Hom T (induced T D) r ∧ ∀ x : D, r x = x := by
  classical
  let C := {D : Finset A // ∃ f : A → D, Hom T (induced T D) f}
  have : Finite C := by dsimp [C]; infer_instance
  have : Nonempty C := ⟨⟨Finset.univ, fun x => ⟨x, Finset.mem_univ _⟩, fun _ _ h => h⟩⟩
  obtain ⟨D, hmin⟩ := Finite.exists_min (fun d : C => d.val.card)
  obtain ⟨f, hf⟩ := D.property
  have hc : IsCore (induced T D.val) := by
    intro e he
    apply Finite.injective_iff_surjective.mpr
    by_contra hn
    obtain ⟨a, ha⟩ := Classical.not_forall.mp hn
    let D' := D.val.erase a.val
    have mem (x : A) : (e (f x)).val ∈ D' := Finset.mem_erase.mpr
      ⟨fun h => ha ⟨f x, Subtype.ext h⟩, (e (f x)).property⟩
    let g (x : A) : D' := ⟨_, mem x⟩
    have hg : Hom T (induced T D') g := fun r t ht => he r _ (hf r t ht)
    exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem a.property)) (hmin ⟨D', g, hg⟩)
  obtain ⟨g, hg, hi⟩ := core_inverse hc (hf.comp (induced_inclusion T D.val))
  exact ⟨D.val, hc, g ∘ f, hg.comp hf, hi⟩

theorem retract_endomorphism {T : Template S A} {D : Finset A} {r : A → D}
    (hr : Hom T (induced T D) r) (fixes : ∀ x : D, r x = x) :
    Hom T T (Subtype.val ∘ r) ∧
    ∀ x, (r (r x) : A) = r x :=
  ⟨(induced_inclusion T D).comp hr, fun x => congrArg Subtype.val (fixes (r x))⟩

theorem retract_solvable [Fintype V] {T : Template S A} {D : Finset A} {r : A → D}
    (hr : Hom T (induced T D) r) (I : Instance S V) :
    Solvable T I ↔ Solvable (induced T D) I :=
  ⟨fun ⟨_, hs⟩ => ⟨_, hr.map_solution hs⟩,
   fun ⟨_, hs⟩ => ⟨_, (induced_inclusion T D).map_solution hs⟩⟩

def pinSig (S : Signature) (A : Type) [Fintype A] : Signature :=
  ⟨S.Sym ⊕ A, Sum.elim S.ar (fun _ => 1)⟩

def withPins [Fintype A] (T : Template S A) : Template (pinSig S A) A :=
  ⟨fun r => match r with
    | .inl s => T.rel s
    | .inr a => fun x => x (0 : Fin 1) = a⟩

theorem pins_poly_iff [Fintype A] (T : Template S A) (f : Op A k) :
    Poly (withPins T) f ↔ Poly T f ∧ Idempotent f := by
  constructor
  · intro h
    exact ⟨fun r => h (.inl r), fun a => h (.inr a) (fun _ _ => a) (fun _ => rfl)⟩
  · rintro ⟨h, hi⟩ (r | a)
    · exact h r
    · intro x hx
      change f (fun i => x i (0 : Fin 1)) = a
      exact (congrArg f (funext hx)).trans (hi a)

abbrev Fact (T : Template S A) := (r : S.Sym) × {t : Tuple A (S.ar r) // T.rel r t}

/-- Attach one canonical copy of the template. Each pin becomes an equality to its copy. -/
noncomputable def removePins [Fintype V] [Fintype A] (T : Template S A)
    (I : Instance (pinSig S A) V) : Instance S (V ⊕ A) := by
  classical
  exact {
    Row := I.Row ⊕ Fact T
    atom := fun row => match row with
      | .inr ⟨r, t, _⟩ => .rel r (Sum.inr ∘ t)
      | .inl i => match I.atom i with
        | .eq x y => .eq (.inl x) (.inl y)
        | .rel (.inl r) v => .rel r (Sum.inl ∘ v)
        | .rel (.inr a) v => .eq (.inl (v (0 : Fin 1))) (.inr a) }

theorem removePins_correct [Fintype V] [Fintype A] {T : Template S A} (core : IsCore T)
    (I : Instance (pinSig S A) V) : Solvable T (removePins T I) ↔ Solvable (withPins T) I := by
  constructor
  · rintro ⟨s, hs⟩
    have he : Hom T T (s ∘ Sum.inr) := fun r t ht => hs (.inr ⟨r, t, ht⟩)
    obtain ⟨g, hg, hfix⟩ := core_inverse core he
    refine ⟨g ∘ s ∘ Sum.inl, fun i => ?_⟩
    have h := hs (.inl i)
    cases e : I.atom i with
    | eq x y => simp [removePins, e, Atom.eval] at h; exact congrArg g h
    | rel r v =>
      cases r with
      | inl r => simp [removePins, e, Atom.eval] at h; exact hg r _ h
      | inr a =>
        simp [removePins, e, Atom.eval] at h
        exact (congrArg g h).trans (hfix a)
  · rintro ⟨s, hs⟩
    refine ⟨Sum.elim s id, ?_⟩
    rintro (i | ⟨r, t, ht⟩)
    · have h := hs i
      cases e : I.atom i with
      | eq x y => rw [e] at h; simpa [removePins, e, Atom.eval] using h
      | rel r v =>
        rw [e] at h
        cases r with
        | inl r =>
          simp only [removePins, e, Atom.eval]
          change T.rel r (s ∘ v) at h
          convert h using 1
          funext j; rfl
        | inr a =>
          simp only [removePins, e, Atom.eval, Sum.elim_inl, Sum.elim_inr, id_eq]
          exact h
    · exact ht

theorem removePins_size [Fintype V] [Fintype A] (T : Template S A)
    (I : Instance (pinSig S A) V) :
    Fintype.card (V ⊕ A) = Fintype.card V + Fintype.card A ∧
    Fintype.card (removePins T I).Row = Fintype.card I.Row + @Fintype.card (Fact T)
      (by classical exact inferInstance) := by
  classical
  exact ⟨Fintype.card_sum, Fintype.card_sum⟩

end ZhukCSP
