import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Defs

namespace ZhukCSP

abbrev Tuple (A : Type) (n : Nat) := Fin n → A
abbrev Op (A : Type) (n : Nat) := Tuple A n → A
abbrev Rel (A : Type) (n : Nat) := Tuple A n → Prop

structure Signature where
  Sym : Type
  [finiteSym : Fintype Sym]
  ar : Sym → Nat

attribute [instance] Signature.finiteSym

structure Template (S : Signature) (A : Type) where
  rel : (r : S.Sym) → Rel A (S.ar r)

/-- The carrier and vocabulary of a finite template are both finite. -/
structure FiniteTemplate (S : Signature) where
  Carrier : Type
  [finiteCarrier : Fintype Carrier]
  structureOn : Template S Carrier

attribute [instance] FiniteTemplate.finiteCarrier

inductive Atom (S : Signature) (V : Type)
  | rel (r : S.Sym) (scope : Tuple V (S.ar r))
  | eq (x y : V)

def Atom.eval (T : Template S A) (s : V → A) : Atom S V → Prop
  | .rel r v => T.rel r (s ∘ v)
  | .eq x y => s x = s y

def Atom.map (f : V → W) : Atom S V → Atom S W
  | .rel r v => .rel r (f ∘ v)
  | .eq x y => .eq (f x) (f y)

@[simp] theorem Atom.eval_map (T : Template S A) (s : W → A) (f : V → W) (c : Atom S V) :
    (c.map f).eval T s ↔ c.eval T (s ∘ f) := by cases c <;> rfl

/-- Rows may repeat, and scopes may contain repeated variables. Equality is logical equality. -/
structure Instance (S : Signature) (V : Type) [Fintype V] where
  Row : Type
  [rows : Fintype Row]
  atom : Row → Atom S V

attribute [instance] Instance.rows

def Solution [Fintype V] (T : Template S A) (I : Instance S V) (s : V → A) :=
  ∀ i, (I.atom i).eval T s

def Solvable [Fintype V] (T : Template S A) (I : Instance S V) := ∃ s, Solution T I s

def Hom (T : Template S A) (U : Template S B) (f : A → B) :=
  ∀ r t, T.rel r t → U.rel r (f ∘ t)

theorem Hom.ident (T : Template S A) : Hom T T id := fun _ _ h => h

theorem Hom.comp {T : Template S A} {U : Template S B} {W : Template S C}
    {f : A → B} {g : B → C} (hg : Hom U W g) (hf : Hom T U f) : Hom T W (g ∘ f) :=
  fun r t h => hg r _ (hf r t h)

theorem Hom.map_solution [Fintype V] {T : Template S A} {U : Template S B} {f : A → B}
    (hf : Hom T U f) {I : Instance S V} {s : V → A} (h : Solution T I s) :
    Solution U I (f ∘ s) := by
  intro i
  have hi := h i
  cases e : I.atom i with
  | eq x y => rw [e] at hi; exact congrArg f hi
  | rel r v => rw [e] at hi; exact hf r _ hi

/-- Prenex pp formula: existentially bind the auxiliary variables and conjoin all rows. -/
structure PP (S : Signature) (V : Type) [Fintype V] where
  Aux : Type
  [auxFin : Fintype Aux]
  body : Instance S (V ⊕ Aux)

attribute [instance] PP.auxFin

def PP.Holds [Fintype V] (P : PP S V) (T : Template S A) (s : V → A) :=
  ∃ w : P.Aux → A, Solution T P.body (Sum.elim s w)

def PPDefinable (T : Template S A) (R : Rel A n) :=
  ∃ P : PP S (Fin n), ∀ x, R x ↔ P.Holds T x

def Preserves (f : Op A k) (R : Rel A n) :=
  ∀ x : Fin k → Tuple A n, (∀ i, R (x i)) → R (fun j => f (fun i => x i j))

def Poly (T : Template S A) (f : Op A k) := ∀ r, Preserves f (T.rel r)

theorem preserves_proj (i : Fin k) (R : Rel A n) : Preserves (fun t => t i) R :=
  fun _ h => h i

theorem preserves_comp {R : Rel A n} {f : Op A k} {g : Fin k → Op A l}
    (hf : Preserves f R) (hg : ∀ i, Preserves (g i) R) :
    Preserves (fun t => f (fun i => g i t)) R :=
  fun x hx => hf _ (fun i => hg i x hx)

theorem poly_proj (T : Template S A) (i : Fin k) : Poly T (fun t => t i) :=
  fun r => preserves_proj i (T.rel r)

theorem poly_comp {T : Template S A} {f : Op A k} {g : Fin k → Op A l}
    (hf : Poly T f) (hg : ∀ i, Poly T (g i)) : Poly T (fun t => f (fun i => g i t)) :=
  fun r => preserves_comp (hf r) (fun i => hg i r)

theorem Poly.solution [Fintype V] {T : Template S A} {f : Op A k} (hf : Poly T f)
    {I : Instance S V} {s : Fin k → V → A} (hs : ∀ i, Solution T I (s i)) :
    Solution T I (fun v => f (fun i => s i v)) := by
  intro j
  have h := fun i => hs i j
  cases e : I.atom j with
  | rel r v => simp only [e, Atom.eval] at h; exact hf r _ h
  | eq x y =>
    simp only [e, Atom.eval] at h
    exact congrArg f (funext h)

theorem Poly.pp [Fintype V] {T : Template S A} {f : Op A k} (hf : Poly T f)
    (P : PP S V) (s : Fin k → V → A) (h : ∀ i, P.Holds T (s i)) :
    P.Holds T (fun v => f (fun i => s i v)) := by
  choose w hw using h
  refine ⟨fun v => f (fun i => w i v), ?_⟩
  convert hf.solution hw using 1
  funext v
  cases v <;> rfl

def Idempotent (f : Op A k) := ∀ a, f (fun _ => a) = a

def spike (i : Fin k) (a b : A) : Tuple A k := fun j => if j = i then b else a

def IsWNU (f : Op A k) := 2 ≤ k ∧ Idempotent f ∧
  ∀ a b (i j : Fin k), f (spike i a b) = f (spike j a b)

def IsMalcev (f : Op A 3) := ∀ x y, f ![x,y,y] = x ∧ f ![y,y,x] = x

def IsMajority (f : Op A 3) := ∀ x y, f ![x,x,y] = x ∧ f ![x,y,x] = x ∧ f ![y,x,x] = x

def IsSemilattice (f : A → A → A) := (∀ x, f x x = x) ∧ (∀ x y, f x y = f y x) ∧
  ∀ x y z, f (f x y) z = f x (f y z)

def affine [Sub A] [Add A] : Op A 3 := fun x => x 0 - x 1 + x 2

end ZhukCSP
