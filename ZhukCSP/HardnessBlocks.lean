import ZhukCSP.Interpretation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

namespace ZhukCSP

/-- Fixed-width pp instruction table. An empty slot imposes no constraint. -/
structure BlockTable (S : Signature) (V : Type) (a r : Nat) where
  code : Vector (Option (Atom S (V ⊕ Fin a))) r

def slotEval (T : Template S A) (s : V → A) : Option (Atom S V) → Prop
  | none => True
  | some c => c.eval T s

def BlockTable.Holds (P : BlockTable S V a r) (T : Template S A) (s : V → A) :=
  ∃ u : Fin a → A, ∀ i : Fin r, slotEval T (Sum.elim s u) P.code[i.val]

theorem slotEval_map (f : V → W) (T : Template S A) (s : W → A) (o : Option (Atom S V)) :
    slotEval T s (o.map (Atom.map f)) ↔ slotEval T (s ∘ f) o := by
  cases o with
  | none => rfl
  | some c => exact Atom.eval_map ..

def BlockTable.rename (P : BlockTable S V a r) (f : V → W) : BlockTable S W a r :=
  ⟨P.code.map (Option.map (Atom.map (Sum.map f id)))⟩

theorem BlockTable.rename_spec (P : BlockTable S V a r) (f : V → W)
    (T : Template S A) (s : W → A) : (P.rename f).Holds T s ↔ P.Holds T (s ∘ f) := by
  apply exists_congr
  intro u; apply forall_congr'; intro i
  simp only [rename,Vector.getElem_map]
  rw [slotEval_map]
  have e : Sum.elim s u ∘ Sum.map f id = Sum.elim (s ∘ f) u := by funext z; cases z <;> rfl
  rw [e]

/-- Number the fixed formula's variables and rows once. Extra witness slots
may be filled with any carrier value. -/
noncomputable def packBlock [Fintype V] (P : PP S V) (ha : Fintype.card P.Aux ≤ a)
    (_hr : Fintype.card P.body.Row ≤ r) : BlockTable S V a r := by
  let ix := Fintype.equivFin P.Aux
  let row := Fintype.equivFin P.body.Row
  exact ⟨Vector.ofFn (fun i => if h : i.val < Fintype.card P.body.Row then
    some ((P.body.atom (row.symm ⟨i.val,h⟩)).map (Sum.map id (fun u => (ix u).castLE ha)))
    else none)⟩

theorem packBlock_spec [Fintype V] [Nonempty A] (P : PP S V)
    (ha : Fintype.card P.Aux ≤ a) (hr : Fintype.card P.body.Row ≤ r)
    (T : Template S A) (s : V → A) : (packBlock P ha hr).Holds T s ↔ P.Holds T s := by
  classical
  let ix := Fintype.equivFin P.Aux
  let row := Fintype.equivFin P.body.Row
  let embed (u : P.Aux) := (ix u).castLE ha
  have eqn (u : Fin a → A) : Sum.elim s u ∘ Sum.map id embed = Sum.elim s (u ∘ embed) := by
    funext z; cases z <;> rfl
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u ∘ embed,fun i => ?_⟩
    have h := hu ((row i).castLE hr)
    simp only [packBlock,Vector.getElem_ofFn] at h
    change slotEval T _ (if h : (row i).val < _ then _ else _) at h
    rw [dite_eq_left (row i).isLt] at h
    change ((P.body.atom (row.symm (row i))).map (Sum.map id embed)).eval T _ at h
    rwa [row.symm_apply_apply,Atom.eval_map,eqn] at h
  · rintro ⟨w,hw⟩
    let u (j : Fin a) := if h : j.val < Fintype.card P.Aux then w (ix.symm ⟨_,h⟩)
      else Classical.choice (inferInstance : Nonempty A)
    have agree : u ∘ embed = w := funext (fun j => by simp [u,embed])
    refine ⟨u,fun i => ?_⟩
    simp only [packBlock,Vector.getElem_ofFn]
    split
    · change ((P.body.atom _).map (Sum.map id embed)).eval T _
      rw [Atom.eval_map,eqn,agree]
      apply hw
    · trivial

end ZhukCSP
