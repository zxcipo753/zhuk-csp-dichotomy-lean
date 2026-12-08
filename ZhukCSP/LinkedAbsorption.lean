import ZhukCSP.Absorption
import Mathlib.Order.Preorder.Finite

namespace ZhukCSP

/-- Outputs reachable while pinning any one argument to the prescribed value. -/
def Pinned (M : Alg S A) (t : Term S X) (b c : A) :=
  ∀ i, ∃ x : X → A, x i = b ∧ t.eval M x = c

private theorem pinned_tensor {M : Alg S A} (hi : M.Idem) (t : Term S X) (u : Term S Y)
    {b c : A} (h : ∀ i, ∃ x, Pinned M u b (x i) ∧ t.eval M x = c) :
    Pinned M (t.tensor u) b c := by
  classical
  rintro ⟨i,j⟩
  obtain ⟨x, hp, hx⟩ := h i
  obtain ⟨y, hy, he⟩ := hp j
  let z : X × Y → A := fun p => if p.1 = i then y p.2 else x p.1
  refine ⟨z, by simpa [z] using hy, ?_⟩
  rw [Term.eval_tensor, ← hx]
  apply congrArg (fun a => t.eval M a)
  funext l
  by_cases hl : l = i
  · subst l; simpa [z] using he
  · simpa [z, hl] using term_idem hi u (x l)

/-- In the WNU setting a maximal finite profile of pinned outputs is closed under every
basic operation. Its fibers absorb by the binary minor of the WNU. -/
theorem exists_transitive_term [Fintype A] {M : Alg S A} (hi : M.Idem)
    (w : Term S (Fin m)) (hw : IsWNU (fun x => w.eval M x))
    (free : ∀ U : Set A, BinaryAbsorbs M U → U.Nonempty → U = Set.univ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (u : Term S X), ∀ b c, Pinned M u b c := by
  classical
  let profiles : Set (Set (A × A)) := {p | ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
    (t : Term S X), p = {z | Pinned M t z.1 z.2}}
  have hne : profiles.Nonempty :=
    ⟨_, Unit, inferInstance, inferInstance, Term.var (), rfl⟩
  obtain ⟨p, hmax⟩ := profiles.toFinite.exists_maximal hne
  obtain ⟨X, hX, hnX, u, rfl⟩ := hmax.1
  refine ⟨X, hX, hnX, u, fun b c => ?_⟩
  let U : Set A := {a | Pinned M u b a}
  have close {Y : Type} [Fintype Y] [Nonempty Y] (t : Term S Y) {a : A}
      (g : ∀ i, ∃ x : Y → A, x i ∈ U ∧ t.eval M x = a) : a ∈ U := by
    have hsub : {z : A × A | Pinned M u z.1 z.2} ⊆
        {z | Pinned M (t.tensor u) z.1 z.2} := by
      intro z hz
      exact pinned_tensor hi _ _ (fun _ => ⟨fun _ => z.2, hz, term_idem hi t z.2⟩)
    exact hmax.2 (show {z : A × A | Pinned M (t.tensor u) z.1 z.2} ∈ profiles from
        ⟨Y × X, inferInstance, inferInstance, t.tensor u, rfl⟩) hsub
        (show (b,a) ∈ _ from pinned_tensor hi t u g)
  have hu : IsSubuniverse M U := by
    intro s x hx
    by_cases hpos : 0 < S.ar s
    · have : Nonempty (Fin (S.ar s)) := ⟨⟨0,hpos⟩⟩
      exact close (.app s Term.var) (fun i => ⟨x, hx i, rfl⟩)
    · have hb : Pinned M u b b := fun _ => ⟨fun _ => b, rfl, term_idem hi u b⟩
      have he : x = fun _ => b := funext (fun i => by have := i.isLt; omega)
      rw [he, hi s b]; exact hb
  obtain ⟨hm, _, hsp⟩ := hw
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have : Nonempty (Fin m) := ⟨i₀⟩
  let minor : Term S (Fin 2) := w.subst (fun i => .var (if i = i₀ then 1 else 0))
  have absorb : BinaryAbsorbs M U := by
    refine ⟨by decide, Set.subset_univ _, hu, fun _ _ _ => Set.mem_univ _, minor, ?_⟩
    intro x j _ h
    let a := x 0
    let d := x 1
    have ev : minor.eval M x = w.eval M (spike i₀ a d) := by
      simp only [minor, Term.eval_subst, Term.eval]
      apply congrArg (fun z => w.eval M z)
      funext l; by_cases e : l = i₀ <;> simp [spike,e,a,d]
    rw [ev]
    apply close w
    intro i
    by_cases hj : j = 0
    · refine ⟨spike i a d, ?_, hsp a d i i₀⟩
      simpa [spike, d] using (h 1 (by omega : (1 : Fin 2) ≠ j))
    · let l := if i = i₀ then i₁ else i₀
      have hl : i ≠ l := by by_cases e : i = i₀ <;> simp_all [l,i₀,i₁]
      refine ⟨spike l a d, ?_, hsp a d l i₀⟩
      simpa [spike, hl, a] using (h 0 (Ne.symm hj))
  have hb : b ∈ U := fun _ => ⟨fun _ => b, rfl, term_idem hi u b⟩
  change c ∈ U
  rw [free U absorb ⟨b,hb⟩]; exact Set.mem_univ _

private theorem full_of_shared [Fintype A] [Nonempty A] {M : Alg S A} {N : Alg S B}
    (hm : M.Idem) (hn : N.Idem) {R : A → B → Prop} (hr : Compatible M N R)
    (onto : ∀ b, ∃ a, R a b) (shared : ∀ a c, Shared R a c)
    {X : Type} [Fintype X] [Nonempty X] (t : Term S X) (ht : ∀ a c, Pinned M t a c)
    (fa : ∀ U : Set A, Absorbing M U Set.univ → U.Nonempty → U = Set.univ)
    (fb : ∀ U : Set B, Absorbing N U Set.univ → U.Nonempty → U = Set.univ) : ∀ a b, R a b := by
  classical
  let good (U : Set A) := ∀ a, ∃ b, R a b ∧ ∀ u ∈ U, R u b
  let a₀ := Classical.choice (inferInstance : Nonempty A)
  have hsing : good {a₀} := by
    intro a; obtain ⟨b,hab,hb⟩ := shared a a₀
    exact ⟨b,hab,by simpa using hb⟩
  obtain ⟨U, hU, hmax⟩ := Finite.exists_le_maximal hsing
  have extend (z : A) (hz : good (insert z U)) : z ∈ U :=
    hmax.2 hz (Set.subset_insert _ _) (Set.mem_insert _ _)
  have sub : IsSubuniverse M U := by
    intro s x hx
    apply extend
    intro a
    obtain ⟨b, hab, hb⟩ := hmax.1 a
    refine ⟨b, hab, ?_⟩
    rintro z (rfl | hz)
    · simpa only [hn s b] using hr s x (fun _ => b) (fun i => hb _ (hx i))
    · exact hb z hz
  have absU : Absorbing M U Set.univ := by
    apply abs_of_term (Set.subset_univ _) sub (fun _ _ _ => Set.mem_univ _) t
    intro x j _ hx
    apply extend
    intro a
    obtain ⟨y,hy,he⟩ := ht (x j) a j
    choose z hz hall using fun i => hmax.1 (y i)
    refine ⟨t.eval N z, he ▸ compatible_term hr t hz, ?_⟩
    rintro v (rfl | hv)
    · apply compatible_term hr
      intro i
      by_cases e : i = j
      · subst i; exact hy ▸ hz j
      · exact hall i _ (hx i e)
    · simpa only [term_idem hm t v] using
        compatible_term hr t (x := fun _ => v) (fun i => hall i v hv)
  have hall := fa U absU ⟨a₀,hU (Set.mem_singleton _)⟩
  let C : Set B := {b | ∀ a, R a b}
  have neC : C.Nonempty := by
    obtain ⟨b, _, hb⟩ := hmax.1 a₀
    exact ⟨b,fun a => hb a (hall.symm ▸ Set.mem_univ a)⟩
  have subC : IsSubuniverse N C := by
    intro s x hx a
    simpa only [hm s a] using hr s (fun _ => a) x (fun i => hx i a)
  have absC : Absorbing N C Set.univ := by
    apply abs_of_term (Set.subset_univ _) subC (fun _ _ _ => Set.mem_univ _) t
    intro x j _ hx a
    obtain ⟨d,hd⟩ := onto (x j)
    obtain ⟨y,hy,he⟩ := ht d a j
    rw [← he]
    apply compatible_term hr
    intro i
    by_cases e : i = j
    · subst i; rwa [hy]
    · exact hx i e _
  have hfull := fb C absC neC
  exact fun a b => (show b ∈ C from hfull.symm ▸ Set.mem_univ b) a

private def tower (R : A → B → Prop) : Nat → A → A → Prop
  | 0 => Shared R
  | n+1 => Shared (tower R n)

private theorem tower_symm (R : A → B → Prop) (n : Nat) {a c : A} :
    tower R n a c → tower R n c a := by
  cases n <;> exact fun ⟨b,ha,hc⟩ => ⟨b,hc,ha⟩

private theorem tower_refl {R : A → B → Prop} (sd : Subdirect R) (a : A) (n : Nat) :
    tower R n a a := by
  induction n with
  | zero => obtain ⟨b,hb⟩ := sd.1 a; exact ⟨b,hb,hb⟩
  | succ n ih => exact ⟨a,ih,ih⟩

private theorem tower_mono {R : A → B → Prop} (sd : Subdirect R) {a c : A} :
    Monotone (fun n => tower R n a c) := by
  exact monotone_nat_of_le_succ (fun n h => ⟨c,h,tower_refl sd c n⟩)

private theorem shared_compatible {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (hr : Compatible M N R) : Compatible M M (Shared R) := by
  intro s x y h
  choose z hx hy using h
  exact ⟨N.op s z, hr s x z hx, hr s y z hy⟩

private theorem tower_compatible {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (hr : Compatible M N R) (n : Nat) : Compatible M M (tower R n) := by
  induction n with
  | zero => exact shared_compatible hr
  | succ n ih => exact shared_compatible ih

/-- Finite linkedness gives a uniform bound on the lengths of the alternating paths. -/
private theorem tower_full [Fintype A] [Nonempty A] {R : A → B → Prop} (sd : Subdirect R)
    (link : Linked R) : ∃ n, ∀ a c, tower R n a c := by
  classical
  have reach (a c : A) : ∃ n, tower R n a c := by
    induction link a c with
    | refl => exact ⟨0,tower_refl sd a 0⟩
    | @tail y z _ hy ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,y,hn,tower_symm R n (tower_mono sd (Nat.zero_le n) hy)⟩
  choose f hf using reach
  obtain ⟨p,hp⟩ := Finite.exists_max (fun p : A × A => f p.1 p.2)
  exact ⟨_, fun a c => tower_mono sd (hp (a,c)) (hf a c)⟩

theorem linked_full_of_transitive_term [Fintype A] [Nonempty A]
    {M : Alg S A} {N : Alg S B} (hm : M.Idem) (hn : N.Idem)
    {R : A → B → Prop} (hr : Compatible M N R) (sd : Subdirect R) (link : Linked R)
    {X : Type} [Fintype X] [Nonempty X] (t : Term S X) (ht : ∀ b c, Pinned M t b c)
    (fa : ∀ U : Set A, Absorbing M U Set.univ → U.Nonempty → U = Set.univ)
    (fb : ∀ U : Set B, Absorbing N U Set.univ → U.Nonempty → U = Set.univ) : ∀ a b, R a b := by
  obtain ⟨n, hfull⟩ := tower_full sd link
  induction n with
  | zero => exact full_of_shared hm hn hr sd.2 hfull t ht fa fb
  | succ n ih =>
    apply ih
    exact full_of_shared hm hm (tower_compatible hr n) (fun a => ⟨a,tower_refl sd a n⟩)
      hfull t ht fa fa

/-- Barto–Kozik absorption for finite idempotent algebras with a WNU term.
The absorbing operation in the conclusion can have arbitrary positive arity. -/
theorem linked_absorption [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {M : Alg S A} {N : Alg S B} (hm : M.Idem) (hn : N.Idem)
    (w : Term S (Fin m)) (hw : IsWNU (fun x => w.eval M x))
    {R : A → B → Prop} (hr : Compatible M N R) (sd : Subdirect R) (link : Linked R)
    (proper : ¬ ∀ a b, R a b) :
    (∃ U : Set A, U.Nonempty ∧ U ≠ Set.univ ∧ Absorbing M U Set.univ) ∨
    (∃ U : Set B, U.Nonempty ∧ U ≠ Set.univ ∧ Absorbing N U Set.univ) := by
  classical
  by_contra! neg
  have fa (U : Set A) (h : Absorbing M U Set.univ) (ne : U.Nonempty) : U = Set.univ :=
    by_contra (fun hne => neg.1 U ne hne h)
  have fb (U : Set B) (h : Absorbing N U Set.univ) (ne : U.Nonempty) : U = Set.univ :=
    by_contra (fun hne => neg.2 U ne hne h)
  obtain ⟨X, _, _, t, ht⟩ := exists_transitive_term hm w hw (fun U h => fa U ⟨2,h⟩)
  exact proper (linked_full_of_transitive_term hm hn hr sd link t ht fa fb)

end ZhukCSP
