import ZhukCSP.PCRectangles
import ZhukCSP.KeyTheorem

namespace ZhukCSP

/-- Alternating paths on the left carrier, with the path length doubled at each step. -/
def overlapPower (R : A → B → Prop) : Nat → A → A → Prop
  | 0 => Shared R
  | n+1 => Shared (overlapPower R n)

theorem overlap_refl {R : A → B → Prop} (sd : Subdirect R) (n : Nat) (a : A) :
    overlapPower R n a a := by
  induction n with
  | zero => obtain ⟨b,h⟩ := sd.1 a; exact ⟨b,h,h⟩
  | succ _ h => exact ⟨a,h,h⟩

theorem overlap_symm {R : A → B → Prop} (n : Nat) {a c : A} (h : overlapPower R n a c) :
    overlapPower R n c a := by
  cases n <;> obtain ⟨b,h,g⟩ := h <;> exact ⟨b,g,h⟩

theorem overlap_mono {R : A → B → Prop} (sd : Subdirect R) (a c : A) :
    Monotone (fun n => overlapPower R n a c) :=
  monotone_nat_of_le_succ (fun n h => ⟨c,h,overlap_refl sd n c⟩)

theorem overlap_compatible {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (hr : Compatible M N R)
    (n : Nat) : Compatible M M (overlapPower R n) := by
  have shared {D : Type} {T : Alg S D} {Q : A → D → Prop} (h : Compatible M T Q) :
      Compatible M M (Shared Q) := by
    intro s x y hp; choose z hx hy using hp; exact ⟨T.op s z,h s x z hx,h s y z hy⟩
  induction n with
  | zero => exact shared hr
  | succ _ ih => exact shared ih

/-- The linked-component congruence of a subdirect relation. Finiteness of operation
arities provides one length bound for all input paths in a compatibility check. -/
def linkedCongruence {M : Alg S A} {N : Alg S B} {R : A → B → Prop} (hr : Compatible M N R)
    (sd : Subdirect R) : Congruence M where
  r a c := ∃ n, overlapPower R n a c
  iseqv := {
    refl a := ⟨0,overlap_refl sd _ a⟩
    symm := fun ⟨n,h⟩ => ⟨n,overlap_symm n h⟩
    trans := by
      rintro a b c ⟨n,h⟩ ⟨k,g⟩
      exact ⟨max n k + 1,b,overlap_mono sd _ _ (le_max_left _ _) h,
        overlap_symm _ (overlap_mono sd _ _ (le_max_right _ _) g)⟩ }
  compat := by
    intro s x y h
    choose f hf using h
    refine ⟨Finset.univ.sup f,overlap_compatible hr _ s x y (fun i => ?_)⟩
    exact overlap_mono sd _ _ (Finset.le_sup (Finset.mem_univ i)) (hf i)

/-- If every pair has a common neighbor, a maximal set of simultaneous neighbors
is itself a center. This uses a symmetric compatible relation on the left carrier. -/
theorem shared_full_of_no_centers [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {w : Op A m} {v : Op B m} (hw : SpecialWNU w) (hv : SpecialWNU v)
    (fa : BinaryFree (singleAlg w)) (ca : CenterFree w) (cb : CenterFree v)
    {R : A → B → Prop} (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R)
    (all : ∀ a c, Shared R a c) : ∀ a b, R a b := by
  classical
  let good (U : Set A) := ∀ a, ∃ b, R a b ∧ ∀ u ∈ U, R u b
  let c := Classical.choice (inferInstance : Nonempty A)
  have seed : good {c} := by
    intro a; obtain ⟨b,h,g⟩ := all a c; exact ⟨b,h,by simpa using g⟩
  obtain ⟨U,sub,maximal⟩ := Finite.exists_le_maximal seed
  let Q (a d : A) := ∃ b, R a b ∧ R d b ∧ ∀ u ∈ U, R u b
  have diag (a : A) : Q a a := by obtain ⟨b,h,g⟩ := maximal.1 a; exact ⟨b,h,h,g⟩
  have cen : IsCentral w U := by
    refine ⟨hw,A,inferInstance,inferInstance,w,Q,hw,⟨fun a => ⟨a,diag a⟩,fun a => ⟨a,diag a⟩⟩,?_,fa,?_⟩
    · intro s x y h; choose b hb hy gu using h
      refine ⟨v b,hr s x b hb,hr s y b hy,fun u hu => ?_⟩
      have he := hr s (fun _ => u) b (fun j => gu j u hu)
      change R (w (fun _ => u)) (v b) at he; rwa [hw.1.2.1] at he
    · intro a; constructor
      · intro ha d; obtain ⟨b,hd,g⟩ := maximal.1 d; exact ⟨b,g a ha,hd,g⟩
      · intro h
        have larger : good (insert a U) := by
          intro d; obtain ⟨b,ha,hd,g⟩ := h d
          exact ⟨b,hd,fun z hz => hz.elim (fun e => e ▸ ha) (g z)⟩
        exact maximal.2 larger (Set.subset_insert _ _) (Set.mem_insert _ _)
  have full := ca U cen ⟨c,sub (Set.mem_singleton _)⟩
  obtain ⟨b,_,hb⟩ := maximal.1 c
  let C : Set B := {b | ∀ a, R a b}
  have hC : IsCentral v C := ⟨hv,A,inferInstance,inferInstance,w,fun b a => R a b,hw,
    ⟨sd.2,sd.1⟩,fun s x y h => hr s y x h,fa,fun _ => Iff.rfl⟩
  have eqn := cb C hC ⟨b,fun a => hb a (full.symm ▸ Set.mem_univ _)⟩
  exact fun a b => (show b ∈ C from eqn.symm ▸ Set.mem_univ _) a

/-- An arbitrary subdirect relation with a simple left factor. Outside binary
absorption and centers, the right input either determines the left or is unrestricted. -/
theorem simple_fiber_dichotomy [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {w : Op A m} {v : Op B m} (hw : SpecialWNU w) (hv : SpecialWNU v)
    (fa : BinaryFree (singleAlg w)) (ca : CenterFree w) (cb : CenterFree v)
    (simple : IsSimpleAlg (singleAlg w)) {R : A → B → Prop}
    (hr : Compatible (singleAlg w) (singleAlg v) R) (sd : Subdirect R) :
    (∀ b, ∃! a, R a b) ∨ ∀ a b, R a b := by
  classical
  rcases simple (linkedCongruence hr sd) with eqn | total
  · left; intro b; obtain ⟨a,h⟩ := sd.2 b
    exact ⟨a,h,fun d hd => eqn d a ⟨0,b,hd,h⟩⟩
  · right
    choose l hl using total
    let n := (Finset.univ : Finset (A × A)).sup (fun p => l p.1 p.2)
    have bound : ∀ a c, overlapPower R n a c :=
      fun a c => overlap_mono sd a c (Finset.le_sup (Finset.mem_univ (a,c))) (hl a c)
    have descend (k) : (∀ a c, overlapPower R k a c) → ∀ a c, R a c := by
      induction k with
      | zero => exact shared_full_of_no_centers hw hv fa ca cb hr sd
      | succ k ih =>
        intro h; apply ih
        exact shared_full_of_no_centers hw hw fa ca ca (overlap_compatible hr k)
          ⟨fun a => ⟨a,overlap_refl sd _ a⟩,fun a => ⟨a,overlap_refl sd _ a⟩⟩ h
    exact descend n bound

end ZhukCSP
