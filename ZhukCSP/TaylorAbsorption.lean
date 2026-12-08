import ZhukCSP.LinkedAbsorption
import Mathlib.Data.Set.Card

namespace ZhukCSP

/-- In coordinate i the two sides of the corresponding binary identity use different variables. -/
def IsTaylor (f : Op A m) := 2 ≤ m ∧ Idempotent f ∧ ∀ i : Fin m,
  ∃ l r : Fin m → Fin 2, l i = 0 ∧ r i = 1 ∧ ∀ x : Fin 2 → A, f (x ∘ l) = f (x ∘ r)

private def outputs (M : Alg S A) (t : Term S X) (U : Set A) : Set A :=
  {c | ∃ x, (∀ i, x i ∈ U) ∧ t.eval M x = c}

private theorem generator [Fintype A] {M : Alg S A} (hi : M.Idem) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (t : Term S X),
      ∀ U : Set A, U.Nonempty → U ⊆ outputs M t U ∧ IsSubuniverse M (outputs M t U) := by
  classical
  let F : Set (Set (Set A × A)) := {p | ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X)
    (t : Term S X), p = {z | z.2 ∈ outputs M t z.1}}
  obtain ⟨p,hp⟩ := F.toFinite.exists_maximal (show F.Nonempty from
    ⟨_,Unit,inferInstance,inferInstance,Term.var (),rfl⟩)
  obtain ⟨X,_,_,t,rfl⟩ := hp.1
  refine ⟨X, inferInstance, inferInstance,t,fun U hne => ⟨?_,?_⟩⟩
  · exact fun c hc => ⟨fun _ => c,fun _ => hc,term_idem hi t c⟩
  · intro s x hx
    by_cases hs : 0 < S.ar s
    · have : Nonempty (Fin (S.ar s)) := ⟨⟨0,hs⟩⟩
      let g : Term S (Fin (S.ar s)) := .app s Term.var
      have incl : {z : Set A × A | z.2 ∈ outputs M t z.1} ⊆
          {z | z.2 ∈ outputs M (g.tensor t) z.1} := by
        rintro z ⟨y,hy,he⟩
        exact ⟨fun p => y p.2,fun _ => hy _,by rw [Term.eval_tensor]; exact (term_idem hi g _).trans he⟩
      have hback := hp.2 (show {z : Set A × A | z.2 ∈ outputs M (g.tensor t) z.1} ∈ F from
        ⟨Fin (S.ar s) × X,inferInstance,inferInstance,g.tensor t,rfl⟩) incl
      apply hback (a := (U,M.op s x))
      choose y hy he using hx
      refine ⟨fun p => y p.1 p.2,fun p => hy _ _,?_⟩
      rw [Term.eval_tensor]; exact congrArg (M.op s) (funext he)
    · obtain ⟨a,ha⟩ := hne
      have he : x = fun _ => a := funext (fun i => by have := i.isLt; omega)
      rw [he, hi s a]
      exact ⟨fun _ => a,fun _ => ha,term_idem hi t a⟩

private def slice (M : Alg S A) (t : Term S X) (b : A) (i : X) : Set A :=
  {c | ∃ x : X → A, x i = b ∧ t.eval M x = c}

private theorem tensor_slice {M : Alg S A} (hi : M.Idem) (t : Term S X) (u : Term S Y)
    (i : X) (j : Y) (b : A) (x : X → A) (hx : x i ∈ slice M u b j) :
    t.eval M x ∈ slice M (t.tensor u) b (i,j) := by
  classical
  obtain ⟨y,hy,he⟩ := hx
  let z : X × Y → A := fun p => if p.1 = i then y p.2 else x p.1
  refine ⟨z,by simpa [z] using hy,?_⟩
  rw [Term.eval_tensor]
  apply congrArg (fun a => t.eval M a)
  funext l
  by_cases e : l = i
  · subst l; simpa [z] using he
  · simpa [z,e] using term_idem hi u (x l)

private theorem taylor_grow {M : Alg S A} [Fintype A] (hi : M.Idem)
    (w : Term S (Fin m)) (hw : IsTaylor (fun x => w.eval M x))
    (free : ∀ U : Set A, BinaryAbsorbs M U → U.Nonempty → U = Set.univ)
    (u : Term S Y) (b : A) (i : Fin m) (j : Y) {U : Set A}
    (hne : U.Nonempty) (hu : IsSubuniverse M U) (incl : U ⊆ slice M u b j)
    (small : U ≠ Set.univ) : U.ncard < (slice M (w.tensor u) b (i,j)).ncard := by
  let D := slice M (w.tensor u) b (i,j)
  have hsub : U ⊆ D := by
    intro c hc
    simpa only [term_idem hi w c] using tensor_slice hi w u i j b (fun _ => c) (incl hc)
  apply Set.ncard_lt_ncard (ht := Set.toFinite _)
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hsub,fun he => small (free U ?_ hne)⟩
  obtain ⟨l,r,hl,hr,eqn⟩ := hw.2.2 i
  refine ⟨by decide, Set.subset_univ _,hu,fun _ _ _ => Set.mem_univ _,
    w.subst (fun a => .var (l a)), ?_⟩
  intro x k _ hx
  simp only [Term.eval_subst,Term.eval]
  change w.eval M (x ∘ l) ∈ U
  rw [he]
  by_cases hk : k = 0
  · have heq : w.eval M (x ∘ l) = w.eval M (x ∘ r) := eqn x
    rw [heq]
    apply tensor_slice hi w u i j b
    exact incl (hx _ (by rw [hr,hk]; decide))
  · apply tensor_slice hi w u i j b
    exact incl (hx _ (by rwa [hl, ne_comm]))

/-- Barto–Kozik's transitive term construction for arbitrary Taylor identities. -/
theorem taylor_transitive_term [Fintype A] {M : Alg S A} (hi : M.Idem)
    (w : Term S (Fin m)) (hw : IsTaylor (fun x => w.eval M x))
    (free : ∀ U : Set A, BinaryAbsorbs M U → U.Nonempty → U = Set.univ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (u : Term S X), ∀ b c, Pinned M u b c := by
  classical
  obtain ⟨Z,_,_,g,hg⟩ := generator hi
  have hm := hw.1
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have aux (n : Nat) (bound : n ≤ Nat.card A) :
      ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y) (u : Term S Y),
        ∀ b j, ∃ U : Set A, U.Nonempty ∧ IsSubuniverse M U ∧ n ≤ U.ncard ∧ U ⊆ slice M u b j := by
    induction n with
    | zero =>
      refine ⟨Unit,inferInstance,inferInstance,Term.var (),fun b _ =>
        ⟨{b},Set.singleton_nonempty _,?_,Nat.zero_le _,?_⟩⟩
      · intro s x hx; rw [show x = (fun _ => b) from funext hx,hi s b]; rfl
      · rintro a rfl; exact ⟨fun _ => a,rfl,rfl⟩
    | succ n ih =>
      obtain ⟨Y,_,_,u,hu⟩ := ih (by omega)
      let v := w.tensor u
      refine ⟨Z × (Fin m × Y),inferInstance,inferInstance,g.tensor v,?_⟩
      rintro b ⟨k,i,j⟩
      obtain ⟨U,hne,hsub,hcard,hin⟩ := hu b j
      let D := slice M v b (i,j)
      have hUD : U ⊆ D := by
        intro c hc
        simpa only [term_idem hi w c] using tensor_slice hi w u i j b (fun _ => c) (hin hc)
      have hD : n+1 ≤ D.ncard := by
        by_cases he : U = Set.univ
        · exact bound.trans (by simpa only [← Set.ncard_univ,← he] using Set.ncard_le_ncard hUD)
        · exact Nat.succ_le_of_lt (hcard.trans_lt (taylor_grow hi w hw free u b i j hne hsub hin he))
      obtain ⟨hinc,hclose⟩ := hg D (hne.mono hUD)
      refine ⟨outputs M g D,(hne.mono hUD).mono hinc,hclose,hD.trans (Set.ncard_le_ncard hinc),?_⟩
      rintro c ⟨x,hx,rfl⟩
      exact tensor_slice hi g v k (i,j) b x (hx k)
  obtain ⟨X,_,_,u,hu⟩ := aux (Nat.card A) le_rfl
  refine ⟨X,inferInstance,inferInstance,u,fun b c i => ?_⟩
  obtain ⟨U,_,_,hc,hin⟩ := hu b i
  have he := Set.eq_of_subset_of_ncard_le (Set.subset_univ U) (by simpa using hc)
  exact hin (he.symm ▸ Set.mem_univ c)

/-- The finite Taylor absorption theorem for a proper linked subdirect product. -/
theorem barto_kozik_absorption [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {M : Alg S A} {N : Alg S B} (hm : M.Idem) (hn : N.Idem)
    (w : Term S (Fin m)) (hw : IsTaylor (fun x => w.eval M x))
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
  obtain ⟨X, _, _, t, ht⟩ := taylor_transitive_term hm w hw (fun U h => fa U ⟨2,h⟩)
  exact proper (linked_full_of_transitive_term hm hn hr sd link t ht fa fb)

end ZhukCSP
