import ZhukCSP.HardnessCosts
import ZhukCSP.SearchCuts

namespace ZhukCSP

/-- Relabel the template for the table representation used by Search.Input. -/
def numberedTemplate (T : Template S A) (e : A ≃ Fin d) : Template S (Fin d) :=
  ⟨fun r x => T.rel r (e.symm ∘ x)⟩

theorem numbered_solvable [Fintype V] (T : Template S A) (e : A ≃ Fin d) (I : Instance S V) :
    Solvable (numberedTemplate T e) I ↔ Solvable T I := by
  have back : Hom (numberedTemplate T e) T e.symm := fun _ _ h => h
  have forth : Hom T (numberedTemplate T e) e := by
    intro r x h
    change T.rel r (e.symm ∘ e ∘ x)
    simpa [Function.comp_def] using h
  exact ⟨fun ⟨_,h⟩ => ⟨_,back.map_solution h⟩,fun ⟨_,h⟩ => ⟨_,forth.map_solution h⟩⟩

def tableInput (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (rows : Vector (Atom S (Fin n)) m) : Search.Input n d := rows.toList.map (atomTable T dec)

theorem tableInput_spec (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (rows : Vector (Atom S (Fin n)) m) :
    Search.Sat (tableInput T dec rows) Finset.univ ↔ Solvable T (indexedInstance rows.get) := by
  apply exists_congr
  intro s
  have all : (∀ j, ((listNetwork (tableInput T dec rows)) j).Satisfied s) ↔
      ∀ i : Fin m, (rows.get i).eval T s := by
    constructor
    · intro h i
      have bound : i.val < (tableInput T dec rows).length := by simp [tableInput]
      have g := h ⟨i.val,bound⟩
      change ((tableInput T dec rows)[i.val]).Satisfied s at g
      change rows[i.val].eval T s
      exact (atomTable_correct ..).1 (by simpa [tableInput] using g)
    · intro h i
      have bound : i.val < m := by simpa [tableInput] using i.isLt
      change ((tableInput T dec rows)[i.val]).Satisfied s
      simp only [tableInput,List.getElem_map,Vector.getElem_toList]
      exact (atomTable_correct ..).2 (h ⟨i.val,bound⟩)
  exact ⟨fun h => all.1 h.2,fun h => ⟨fun _ => Finset.mem_univ _,all.2 h⟩⟩

/-- The extensional encoding has one table per output row. Each table stores
at most (d+1)^h tuples with h = max(2, maximum relation arity). -/
theorem tableInput_size (T : Template S (Fin d)) (dec : ∀ r, DecidablePred (T.rel r))
    (rows : Vector (Atom S (Fin n)) m) :
    (tableInput T dec rows).length = m ∧ ∀ t ∈ tableInput T dec rows,
      t.arity ≤ max 2 (Finset.univ.sup S.ar) ∧ t.rows.card ≤ (d+1) ^ max 2 (Finset.univ.sup S.ar) := by
  refine ⟨by simp [tableInput],?_⟩
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  have ar : (atomTable T dec a).arity ≤ max 2 (Finset.univ.sup S.ar) := by
    cases a with
    | eq => exact le_max_left ..
    | rel r _ => exact (Finset.le_sup (f := S.ar) (Finset.mem_univ r)).trans (le_max_right ..)
  refine ⟨ar,?_⟩
  apply (atomTable T dec a).rows.card_le_univ.trans
  simp only [Tuple,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.le_succ d) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) ar)

theorem compile_to_tableInput [Fintype A] [Nonempty A] (T : Template S A) (core : IsCore T)
    (G : GadgetProgram (pinSig S A) U) {E : Template U B} (sem : G.Defines (withPins T) E)
    (P : PinTable S A) (hp : P.Exact T) (dec : ∀ r, DecidablePred ((numberedTemplate T P.label).rel r))
    (input : Vector (Atom U (Fin n)) m) :
    Search.Sat (tableInput (numberedTemplate T P.label) dec (G.compile P input)) Finset.univ ↔
      Solvable E (indexedInstance input.get) := (tableInput_spec ..).trans
    ((numbered_solvable ..).trans (G.compile_correct P sem hp core input))

end ZhukCSP
