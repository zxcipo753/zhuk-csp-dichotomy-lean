import ZhukCSP.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation

namespace ZhukCSP

structure Alg (S : Signature) (A : Type) where
  op : (s : S.Sym) → Op A (S.ar s)

inductive Term (S : Signature) (X : Type) where
  | var (i : X)
  | app (s : S.Sym) (args : Tuple (Term S X) (S.ar s))

def Term.eval (M : Alg S A) (x : X → A) : Term S X → A
  | .var i => x i
  | .app s ts => M.op s (fun i => (ts i).eval M x)

def Term.subst (t : Term S X) (σ : X → Term S Y) : Term S Y :=
  match t with
  | .var i => σ i
  | .app s ts => .app s (fun i => (ts i).subst σ)

@[simp] theorem Term.eval_subst (t : Term S X) (σ : X → Term S Y) (M : Alg S A) (x : Y → A) :
    (t.subst σ).eval M x = t.eval M (fun i => (σ i).eval M x) := by
  induction t with
  | var => rfl
  | app s ts ih => exact congrArg (M.op s) (funext ih)

def Term.tensor (t : Term S X) (u : Term S Y) : Term S (X × Y) :=
  t.subst (fun i => u.subst (fun j => .var (i,j)))

@[simp] theorem Term.eval_tensor (t : Term S X) (u : Term S Y) (M : Alg S A) (x : X × Y → A) :
    (t.tensor u).eval M x = t.eval M (fun i => u.eval M (fun j => x (i,j))) := by
  simp [Term.tensor, Term.eval]

def IsSubuniverse (M : Alg S A) (U : Set A) :=
  ∀ s x, (∀ i, x i ∈ U) → M.op s x ∈ U

theorem term_closed {M : Alg S A} {U : Set A} (h : IsSubuniverse M U)
    (t : Term S X) (x : X → A) (hx : ∀ i, x i ∈ U) : t.eval M x ∈ U := by
  induction t with
  | var i => exact hx i
  | app s _ ih => exact h s _ ih

def Alg.Idem (M : Alg S A) := ∀ s, Idempotent (M.op s)

theorem term_idem {M : Alg S A} (h : M.Idem) (t : Term S X) (a : A) :
    t.eval M (fun _ => a) = a := by
  induction t with
  | var => rfl
  | app s _ ih => exact (congrArg (M.op s) (funext ih)).trans (h s a)

def Compatible (M : Alg S A) (N : Alg S B) (R : A → B → Prop) :=
  ∀ s x y, (∀ i, R (x i) (y i)) → R (M.op s x) (N.op s y)

theorem compatible_term {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (hr : Compatible M N R) (t : Term S X) {x : X → A} {y : X → B}
    (h : ∀ i, R (x i) (y i)) : R (t.eval M x) (t.eval N y) := by
  induction t with
  | var i => exact h i
  | app s _ ih => exact hr s _ _ ih

def Subdirect (R : A → B → Prop) := (∀ a, ∃ b, R a b) ∧ (∀ b, ∃ a, R a b)
def Shared (R : A → B → Prop) (a c : A) := ∃ b, R a b ∧ R c b
def Linked (R : A → B → Prop) := ∀ a c, Relation.ReflTransGen (Shared R) a c

/-- All entries belong to the ambient set; at most one can lie outside the smaller set. -/
def AbsorbsWith (M : Alg S A) (t : Term S X) (U D : Set A) :=
  ∀ (x : X → A) (j : X), (∀ i, x i ∈ D) → (∀ i, i ≠ j → x i ∈ U) → t.eval M x ∈ U

def Absorbs (M : Alg S A) (k : Nat) (U D : Set A) :=
  0 < k ∧ U ⊆ D ∧ IsSubuniverse M U ∧ IsSubuniverse M D ∧
    ∃ t : Term S (Fin k), AbsorbsWith M t U D

abbrev BinaryAbsorbs (M : Alg S A) (U : Set A) := Absorbs M 2 U Set.univ
abbrev TernaryAbsorbs (M : Alg S A) (U : Set A) := Absorbs M 3 U Set.univ
def Absorbing (M : Alg S A) (U D : Set A) := ∃ k, Absorbs M k U D

theorem abs_of_term [Fintype X] [Nonempty X] {M : Alg S A} {U D : Set A}
    (sub : U ⊆ D) (hu : IsSubuniverse M U) (hd : IsSubuniverse M D)
    (t : Term S X) (h : AbsorbsWith M t U D) : Absorbing M U D := by
  let e := Fintype.equivFin X
  refine ⟨_, Fintype.card_pos, sub, hu, hd, t.subst (fun i => .var (e i)), ?_⟩
  intro x j hx hj
  simp only [Term.eval_subst, Term.eval]
  exact h _ (e.symm j) (fun i => hx _) (fun i hi => hj _ (fun he => hi (e.eq_symm_apply.mpr he)))

theorem absorbing_trans {M : Alg S A} {U D E : Set A} (h : Absorbing M U D)
    (g : Absorbing M D E) : Absorbing M U E := by
  obtain ⟨k, hk, hud, hu, _, t, ht⟩ := h
  obtain ⟨l, hl, hde, _, he, s, hs⟩ := g
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  apply abs_of_term (hud.trans hde) hu he (t.tensor s)
  rintro x ⟨a,b⟩ hx hj
  rw [Term.eval_tensor]
  apply ht _ a
  · exact fun i => hs _ b (fun j => hx _) (fun j h => hud (hj (i,j) (by simp_all)))
  · exact fun i hi => term_closed hu s _ (fun j => hj (i,j) (by simp_all))

theorem absorbing_inter {M : Alg S A} {U V D : Set A} (h : Absorbing M U D)
    (g : Absorbing M V D) : Absorbing M (U ∩ V) D := by
  obtain ⟨k, hk, hud, hu, hd, t, ht⟩ := h
  obtain ⟨l, hl, _, hv, _, s, hs⟩ := g
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  apply abs_of_term (U := U ∩ V) (fun _ hx => hud hx.1) (fun r x hx => ⟨hu r x (fun i => (hx i).1),
    hv r x (fun i => (hx i).2)⟩) hd (t.tensor s)
  rintro x ⟨a,b⟩ hx hj
  rw [Term.eval_tensor]
  constructor
  · apply ht _ a (fun i => term_closed hd s _ (fun j => hx _))
    exact fun i hi => term_closed hu s _ (fun j => (hj (i,j) (by simp_all)).1)
  · apply term_closed hv
    exact fun i => hs _ b (fun j => hx _) (fun j h => (hj (i,j) (by simp_all)).2)

def AlgHom (M : Alg S A) (N : Alg S B) (f : A → B) :=
  ∀ s x, f (M.op s x) = N.op s (f ∘ x)

theorem hom_term {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    (t : Term S X) (x : X → A) : f (t.eval M x) = t.eval N (f ∘ x) := by
  induction t with
  | var => rfl
  | app s _ ih => exact (hf s _).trans (congrArg (N.op s) (funext ih))

theorem preimage_absorbs {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    {U : Set B} (h : Absorbs N k U Set.univ) : Absorbs M k (f ⁻¹' U) Set.univ := by
  obtain ⟨hk, _, hu, _, t, ht⟩ := h
  refine ⟨hk, Set.subset_univ _, fun s x hx => ?_, fun _ _ _ => Set.mem_univ _, t, ?_⟩
  · change f (M.op s x) ∈ U
    rw [hf s x]; exact hu s _ hx
  · intro x j _ hj
    change f (t.eval M x) ∈ U
    rw [hom_term hf]; exact ht _ j (fun _ => Set.mem_univ _) hj

theorem neighbor_absorbs {M : Alg S A} {N : Alg S B} {R : A → B → Prop}
    (hr : Compatible M N R) (onto : ∀ b, ∃ a, R a b) {U : Set A}
    (h : Absorbs M k U Set.univ) : Absorbs N k {b | ∃ a ∈ U, R a b} Set.univ := by
  classical
  obtain ⟨hk, _, hu, _, t, ht⟩ := h
  refine ⟨hk, Set.subset_univ _, ?_, fun _ _ _ => Set.mem_univ _, t, ?_⟩
  · intro s x hx
    choose y hy hr' using hx
    exact ⟨_, hu s _ hy, hr s _ _ hr'⟩
  · intro x j _ hj
    have hh (i) : ∃ a, R a (x i) ∧ (i ≠ j → a ∈ U) := by
      by_cases e : i = j
      · obtain ⟨a, ha⟩ := onto (x i)
        exact ⟨a, ha, fun hn => (hn e).elim⟩
      · obtain ⟨a, ha, hR⟩ := hj i e
        exact ⟨a, hR, fun _ => ha⟩
    choose y hy hym using hh
    exact ⟨_, ht y j (fun _ => Set.mem_univ _) hym, compatible_term hr t hy⟩

theorem image_absorbs {M : Alg S A} {N : Alg S B} {f : A → B}
    (hf : AlgHom M N f) (surj : Function.Surjective f) {U : Set A}
    (h : Absorbs M k U Set.univ) : Absorbs N k (f '' U) Set.univ := by
  apply neighbor_absorbs (R := fun a b => f a = b) _ surj h
  intro s x y hxy
  exact (hf s x).trans (congrArg (N.op s) (funext hxy))

structure Congruence (M : Alg S A) extends Setoid A where
  compat : Compatible M M r

noncomputable def Congruence.quotAlg {M : Alg S A} (θ : Congruence M) :
    Alg S (Quotient θ.toSetoid) :=
  ⟨fun s x => Quotient.mk θ.toSetoid (M.op s (fun i => (x i).out))⟩

theorem quotient_hom {M : Alg S A} (θ : Congruence M) :
    AlgHom M θ.quotAlg (Quotient.mk θ.toSetoid) := by
  intro s x
  apply Quotient.sound
  exact θ.compat s _ _ (fun i => θ.symm (Quotient.exact (Quotient.out_eq _)))

def oneOpSig (m : Nat) : Signature := ⟨Unit, fun _ => m⟩
def singleAlg (w : Op A m) : Alg (oneOpSig m) A := ⟨fun _ => w⟩
def SpecialWNU (w : Op A m) := IsWNU w ∧
  ∀ x y (i : Fin m), w (spike i x (w (spike i x y))) = w (spike i x y)

/-- Zhuk's relational center in the single-special-WNU signature (§3.5). -/
def IsCentral [Finite A] (w : Op A m) (C : Set A) := SpecialWNU w ∧
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (v : Op B m) (R : A → B → Prop),
    SpecialWNU v ∧ Subdirect R ∧ Compatible (singleAlg w) (singleAlg v) R ∧
    (∀ U : Set B, BinaryAbsorbs (singleAlg v) U → U.Nonempty → U = Set.univ) ∧
    ∀ a, a ∈ C ↔ ∀ b, R a b

theorem exists_minimal_absorbing [Fintype A] {M : Alg S A} {D : Set A}
    (h : Absorbing M D Set.univ) (hne : D.Nonempty) :
    ∃ U ⊆ D, U.Nonempty ∧ Absorbing M U Set.univ ∧
      ∀ V ⊆ U, V.Nonempty → Absorbing M V Set.univ → V = U := by
  classical
  let F := {U : Finset A // (↑U : Set A) ⊆ D ∧ U.Nonempty ∧ Absorbing M (↑U) Set.univ}
  have : Finite F := by dsimp [F]; infer_instance
  have : Nonempty F := ⟨⟨D.toFinset, by simpa using And.intro (Set.Subset.rfl (s := D)) (And.intro hne h)⟩⟩
  obtain ⟨U, hm⟩ := Finite.exists_min (fun u : F => u.val.card)
  refine ⟨↑U.val, U.property.1, U.property.2.1, U.property.2.2, ?_⟩
  intro V hv hn ha
  have hV : (V.toFinset : Set A) ⊆ D ∧ V.toFinset.Nonempty ∧ Absorbing M (↑V.toFinset) Set.univ := by
    simpa using And.intro (hv.trans U.property.1) (And.intro hn ha)
  have he := Finset.eq_of_subset_of_card_le (show V.toFinset ⊆ U.val by simpa using hv) (hm ⟨_,hV⟩)
  simpa using congrArg (fun s : Finset A => (s : Set A)) he

def Alg.prod (M : Alg S A) (N : Alg S B) : Alg S (A × B) :=
  ⟨fun s x => (M.op s (Prod.fst ∘ x), N.op s (Prod.snd ∘ x))⟩

theorem prod_absorbing {M : Alg S A} {N : Alg S B} {U : Set A} {V : Set B}
    (h : Absorbing M U Set.univ) (g : Absorbing N V Set.univ) :
    Absorbing (M.prod N) (U ×ˢ V) Set.univ := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  exact absorbing_inter
    ⟨k,preimage_absorbs (show AlgHom (M.prod N) M Prod.fst from fun _ _ => rfl) hk⟩
    ⟨l,preimage_absorbs (show AlgHom (M.prod N) N Prod.snd from fun _ _ => rfl) hl⟩

theorem fst_absorbs [Nonempty B] {M : Alg S A} {N : Alg S B} {D : Set (A × B)}
    (h : Absorbs (M.prod N) k D Set.univ) : Absorbs M k (Prod.fst '' D) Set.univ :=
  image_absorbs (fun _ _ => rfl : AlgHom (M.prod N) M Prod.fst)
    (fun a => ⟨(a, Classical.choice (inferInstance : Nonempty B)),rfl⟩) h

theorem central_subuniverse [Finite A] {w : Op A m} {C : Set A} (h : IsCentral w C) :
    IsSubuniverse (singleAlg w) C := by
  obtain ⟨_,B,_,_,v,R,hv,_,hr,_,hc⟩ := h
  intro s x hx
  apply (hc _).mpr
  intro b
  have hb := hr s x (fun _ => b) (fun i => (hc _).mp (hx i) b)
  change R (w x) (v (fun _ => b)) at hb
  rwa [hv.1.2.1 b] at hb

/-- Polynomial operations are terms with parameters from the carrier. -/
def PolynomiallyComplete (M : Alg S A) := ∀ (k : Nat) (f : Op A k),
  ∃ t : Term S (Fin k ⊕ A), ∀ x, t.eval M (Sum.elim x id) = f x

def PCSubuniverse [Finite A] (w : Op A m) (U : Set A) :=
  ∃ (n : Nat) (θ : Fin n → Congruence (singleAlg w)) (a : Fin n → A),
    (∀ j, PolynomiallyComplete (θ j).quotAlg ∧
      (∀ V, BinaryAbsorbs (θ j).quotAlg V → V.Nonempty → V = Set.univ) ∧
      ∀ V, IsCentral ((θ j).quotAlg.op ()) V → V.Nonempty → V = Set.univ) ∧
    ∀ x, x ∈ U ↔ ∀ j, (θ j).r x (a j)

/-- The three nonlinear restriction types in Zhuk's algorithm (§§2, 5, 6.2). -/
def StrongSubuniverse [Finite A] (w : Op A m) (U : Set A) :=
  BinaryAbsorbs (singleAlg w) U ∨ IsCentral w U ∨ PCSubuniverse w U

end ZhukCSP
