import ZhukCSP.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ZhukCSP

def PP.rename [Fintype V] [Fintype W] (P : PP S V) (f : V → W) : PP S W :=
  { Aux := P.Aux
    body := { Row := P.body.Row, atom := fun i => (P.body.atom i).map (Sum.map f id) } }

theorem PP.holds_rename [Fintype V] [Fintype W] (P : PP S V) (f : V → W)
    (T : Template S A) (s : W → A) : (P.rename f).Holds T s ↔ P.Holds T (s ∘ f) := by
  apply exists_congr
  intro w
  apply forall_congr'
  intro i
  apply (Atom.eval_map ..).trans
  have he : (Sum.elim s w) ∘ Sum.map f id = Sum.elim (s ∘ f) w := by
    funext z; cases z <;> rfl
  exact iff_of_eq (congrArg (fun a => (P.body.atom i).eval T a) he)

def PP.single [Fintype V] (a : Atom S V) : PP S V :=
  { Aux := Empty, body := { Row := Unit, atom := fun _ => a.map Sum.inl } }

theorem PP.holds_single [Fintype V] (a : Atom S V) (T : Template S A) (s : V → A) :
    (PP.single a).Holds T s ↔ a.eval T s := by
  constructor
  · rintro ⟨w,h⟩; exact (Atom.eval_map T (Sum.elim s w) Sum.inl a).mp (h ())
  · intro h; exact ⟨Empty.elim, fun _ => (Atom.eval_map ..).mpr h⟩

/-- The row index tags each private block of witnesses, including repeated uses of one formula. -/
def flatten [Fintype V] [Fintype J] (P : J → PP S V) :
    Instance S (V ⊕ (j : J) × (P j).Aux) :=
  { Row := (j : J) × (P j).body.Row
    atom := fun ⟨j,i⟩ => ((P j).body.atom i).map (Sum.map id (fun w => ⟨j,w⟩)) }

theorem flatten_correct [Fintype V] [Fintype J] (P : J → PP S V) (T : Template S A) :
    Solvable T (flatten P) ↔ ∃ s, ∀ j, (P j).Holds T s := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a ∘ Sum.inl, fun j => ⟨fun w => a (.inr ⟨j,w⟩), fun i => ?_⟩⟩
    have hi := (Atom.eval_map ..).mp (h ⟨j,i⟩)
    convert hi using 1
    funext z; cases z <;> rfl
  · rintro ⟨s,h⟩
    choose w hw using h
    refine ⟨Sum.elim s (fun ⟨j,u⟩ => w j u), ?_⟩
    rintro ⟨j,i⟩
    apply (Atom.eval_map ..).mpr
    convert hw j i using 1
    funext z; cases z <;> rfl

theorem flatten_size [Fintype V] [Fintype J] (P : J → PP S V) :
    Fintype.card (V ⊕ (j : J) × (P j).Aux) = Fintype.card V + ∑ j, Fintype.card (P j).Aux ∧
    Fintype.card (flatten P).Row = ∑ j, Fintype.card (P j).body.Row := by
  exact ⟨by rw [Fintype.card_sum,Fintype.card_sigma],Fintype.card_sigma⟩

theorem flatten_size_bound [Fintype V] [Fintype J] (P : J → PP S V) (a r : Nat)
    (ha : ∀ j, Fintype.card (P j).Aux ≤ a) (hr : ∀ j, Fintype.card (P j).body.Row ≤ r) :
    Fintype.card (V ⊕ (j : J) × (P j).Aux) ≤ Fintype.card V + Fintype.card J * a ∧
    Fintype.card (flatten P).Row ≤ Fintype.card J * r := by
  rw [(flatten_size P).1,(flatten_size P).2]
  exact ⟨Nat.add_le_add_left (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)) _,
    by simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hr j)⟩

/-- Definitions for every relation in the expanded signature, including atomic definitions
for the retained symbols. Equality is translated by its logical atom. -/
def expandRow [Fintype V] (P : (r : U.Sym) → PP S (Fin (U.ar r))) : Atom U V → PP S V
  | .eq x y => PP.single (.eq x y)
  | .rel r v => (P r).rename v

theorem pp_expansion_correct [Fintype V] (T : Template S A) (E : Template U A)
    (P : (r : U.Sym) → PP S (Fin (U.ar r))) (h : ∀ r t, (P r).Holds T t ↔ E.rel r t)
    (I : Instance U V) : Solvable T (flatten (fun j => expandRow P (I.atom j))) ↔ Solvable E I := by
  rw [flatten_correct]
  apply exists_congr
  intro s
  apply forall_congr'
  intro j
  cases I.atom j with
  | eq x y => exact PP.holds_single _ _ _
  | rel r v => exact ((P r).holds_rename v T s).trans (h r _)

structure Interpretation (T : Template S A) (E : Template U B) where
  dim : Nat
  positive : 0 < dim
  domain : PP S (Fin dim)
  decode : {t : Tuple A dim // domain.Holds T t} → B
  onto : Function.Surjective decode
  equality : PP S (Bool × Fin dim)
  eq_spec : ∀ a b, equality.Holds T (fun p => if p.1 then b.val p.2 else a.val p.2) ↔
    decode a = decode b
  graph : (r : U.Sym) → PP S (Fin (U.ar r) × Fin dim)
  graph_spec : ∀ r (x : Fin (U.ar r) → {t // domain.Holds T t}),
    (graph r).Holds T (fun p => (x p.1).val p.2) ↔ E.rel r (fun i => decode (x i))

namespace Interpretation
variable {T : Template S A} {E : Template U B} (K : Interpretation T E)

def atomBlock [Fintype V] : Atom U V → PP S (V × Fin K.dim)
  | .rel r v => (K.graph r).rename (fun p => (v p.1, p.2))
  | .eq x y => K.equality.rename (fun p => (if p.1 then y else x, p.2))

def blocks [Fintype V] (I : Instance U V) : V ⊕ I.Row → PP S (V × Fin K.dim)
  | .inl v => K.domain.rename (fun j => (v,j))
  | .inr i => K.atomBlock (I.atom i)

theorem atomBlock_correct [Fintype V] (c : Atom U V) (s : V × Fin K.dim → A)
    (hd : ∀ v, K.domain.Holds T (fun j => s (v,j))) :
    (K.atomBlock c).Holds T s ↔ c.eval E (fun v => K.decode ⟨_,hd v⟩) := by
  cases c with
  | rel r v =>
    exact ((K.graph r).holds_rename _ _ _).trans (K.graph_spec r (fun j => ⟨_, hd (v j)⟩))
  | eq x y =>
    rw [atomBlock, PP.holds_rename]
    convert K.eq_spec ⟨_,hd x⟩ ⟨_,hd y⟩ using 2
    · funext p; cases p with | mk b j => cases b <;> rfl
    · rfl

theorem correct [Fintype V] (I : Instance U V) :
    Solvable T (flatten (K.blocks I)) ↔ Solvable E I := by
  rw [flatten_correct]
  constructor
  · rintro ⟨s,hs⟩
    have hd v := (K.domain.holds_rename (fun j => (v,j)) T s).mp (hs (.inl v))
    exact ⟨_,fun i => (K.atomBlock_correct _ s hd).mp (hs (.inr i))⟩
  · rintro ⟨a,ha⟩
    choose x hx using fun v => K.onto (a v)
    let s (p : V × Fin K.dim) := (x p.1).val p.2
    have hd v : K.domain.Holds T (fun j => s (v,j)) := (x v).property
    refine ⟨s, ?_⟩
    rintro (v | i)
    · exact (K.domain.holds_rename _ _ _).mpr (hd v)
    · apply (K.atomBlock_correct _ s hd).mpr
      convert ha i using 1
      exact funext hx

end Interpretation
end ZhukCSP
