import ZhukCSP.Reductions
import ZhukCSP.Central

namespace ZhukCSP

/-- The spike identities on the original template, with unrestricted diagonal. -/
def HasWNU (T : Template S A) : Prop :=
  ∃ n ≥ 2, ∃ f : Op A n, Poly T f ∧ ∀ a b i j, f (spike i a b) = f (spike j a b)

theorem HasWNU.of_idempotent {T : Template S A} {w : Op A n} (p : Poly T w) (h : IsWNU w) :
    HasWNU T := ⟨n, h.1, w, p, h.2.2⟩

/-- Apply the backwards homomorphism to the arguments and the forwards one to the result. -/
theorem HasWNU.transfer {T : Template S A} {U : Template S B} {g : A → B} {h : B → A}
    (hw : HasWNU T) (forth : Hom T U g) (back : Hom U T h) : HasWNU U := by
  obtain ⟨n, hn, f, pf, spikes⟩ := hw
  refine ⟨n, hn, fun x => g (f (h ∘ x)), ?_, ?_⟩
  · intro s x hx
    exact forth s _ (pf s (fun i => h ∘ x i) (fun i => back s _ (hx i)))
  · intro a b i j
    change g (f (h ∘ spike i a b)) = g (f (h ∘ spike j a b))
    rw [map_spike, map_spike, spikes (h a) (h b) i j]

/-- The diagonal is an endomorphism. On a finite core a positive power is the identity. -/
theorem hasWNU_iff_idempotent_on_core [Fintype A] {T : Template S A} (core : IsCore T) :
    HasWNU T ↔ ∃ (n : Nat) (w : Op A n), Poly T w ∧ IsWNU w := by
  refine ⟨?_, fun ⟨_, _, p, h⟩ => .of_idempotent p h⟩
  rintro ⟨n, hn, f, pf, spikes⟩
  let diag (a : A) := f (fun _ => a)
  have endo : Hom T T diag := fun s x hx => pf s (fun _ => x) (fun _ => hx)
  obtain ⟨g, hg, inverse⟩ := core_inverse core endo
  exact ⟨n, fun x => g (f x), fun s x hx => hg s _ (pf s x hx),
    hn, inverse, fun a b i j => congrArg g (spikes a b i j)⟩

theorem hasWNU_iff_core [Fintype A] {T : Template S A} {D : Finset A}
    (core : IsCore (induced T D)) {r : A → D} (hr : Hom T (induced T D) r) :
    HasWNU T ↔ ∃ (n : Nat) (w : Op D n), Poly (induced T D) w ∧ IsWNU w := by
  rw [← hasWNU_iff_idempotent_on_core core]
  exact ⟨fun h => h.transfer hr (induced_inclusion T D),
    fun h => h.transfer (induced_inclusion T D) hr⟩

theorem hasWNU_iff_exists_core [Fintype A] (T : Template S A) :
    HasWNU T ↔ ∃ D : Finset A, IsCore (induced T D) ∧ (∃ r, Hom T (induced T D) r) ∧
      ∃ (n : Nat) (w : Op D n), Poly (induced T D) w ∧ IsWNU w := by
  constructor
  · intro h
    obtain ⟨D, core, r, hr, _⟩ := exists_core_retract T
    exact ⟨D, core, ⟨r, hr⟩, (hasWNU_iff_core core hr).mp h⟩
  · rintro ⟨D, core, ⟨r, hr⟩, h⟩
    exact (hasWNU_iff_core core hr).mpr h

end ZhukCSP
