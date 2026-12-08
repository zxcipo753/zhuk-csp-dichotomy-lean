import ZhukCSP.HardnessBlocks
import ZhukCSP.HardnessVerifier

namespace ZhukCSP

structure GadgetProgram (S U : Signature) where
  dim : Nat
  aux : Nat
  width : Nat
  dom : BlockTable S (Fin dim) aux width
  eqn : BlockTable S (Bool × Fin dim) aux width
  rel : (s : U.Sym) → BlockTable S (Fin (U.ar s) × Fin dim) aux width

namespace GadgetProgram
variable (G : GadgetProgram S U)

def block (rows : Fin m → Atom U (Fin n)) : Fin n ⊕ Fin m → BlockTable S (Fin n × Fin G.dim) G.aux G.width
  | .inl v => G.dom.rename (fun j => (v,j))
  | .inr i => match rows i with
    | .eq x y => G.eqn.rename (fun z => (if z.1 then y else x,z.2))
    | .rel s v => (G.rel s).rename (fun z => (v z.1,z.2))

/-- Read just one stored instruction before renaming its arguments. -/
def slot (rows : Fin m → Atom U (Fin n)) (b : Fin n ⊕ Fin m) (k : Fin G.width) :
    Option (Atom S ((Fin n × Fin G.dim) ⊕ Fin G.aux)) :=
  match b with
  | .inl v => G.dom.code[k.val].map (Atom.map (Sum.map (fun j => (v,j)) id))
  | .inr i => match rows i with
    | .eq x y => G.eqn.code[k.val].map (Atom.map (Sum.map (fun z => (if z.1 then y else x,z.2)) id))
    | .rel s v => (G.rel s).code[k.val].map (Atom.map (Sum.map (fun z => (v z.1,z.2)) id))

theorem slot_eq (rows : Fin m → Atom U (Fin n)) (b : Fin n ⊕ Fin m) (k : Fin G.width) :
    G.slot rows b k = (G.block rows b).code[k.val] := by
  cases b with
  | inl => simp [slot,block,BlockTable.rename]
  | inr i => cases e : rows i <;> simp [slot,block,e,BlockTable.rename]

def Defines (G : GadgetProgram S U) (T : Template S A) (E : Template U B) :=
  ∀ {n m} (rows : Fin m → Atom U (Fin n)), (∃ s, ∀ b, (G.block rows b).Holds T s) ↔
    Solvable E (indexedInstance rows)

theorem defines_of_formulas {T : Template S A} {E : Template U B} (K : Interpretation T E)
    (d : BlockTable S (Fin K.dim) a r) (e : BlockTable S (Bool × Fin K.dim) a r)
    (g : (s : U.Sym) → BlockTable S (Fin (U.ar s) × Fin K.dim) a r)
    (hd : ∀ x, d.Holds T x ↔ K.domain.Holds T x)
    (he : ∀ x, e.Holds T x ↔ K.equality.Holds T x)
    (hg : ∀ s x, (g s).Holds T x ↔ (K.graph s).Holds T x) :
    (GadgetProgram.mk K.dim a r d e g).Defines T E := by
  intro n m rows
  let I := indexedInstance rows
  rw [← K.correct I,flatten_correct]
  apply exists_congr
  intro x
  apply forall_congr'
  rintro (v | i)
  · exact (BlockTable.rename_spec ..).trans ((hd _).trans (PP.holds_rename ..).symm)
  · cases eqn : rows i with
    | eq x y => simp only [block,I,indexedInstance,Interpretation.blocks,Interpretation.atomBlock,
        eqn,BlockTable.rename_spec,he,PP.holds_rename]
    | rel s v => simp only [block,I,indexedInstance,Interpretation.blocks,Interpretation.atomBlock,
        eqn,BlockTable.rename_spec,hg,PP.holds_rename]

/-- The domain, equality, and largest
relation formula determine the common auxiliary and row capacities. -/
theorem of_interpretation [Nonempty A] {T : Template S A} {E : Template U B}
    (K : Interpretation T E) : ∃ G : GadgetProgram S U, G.Defines T E ∧ G.dim = K.dim := by
  classical
  let capacity (i : Nat) (j : Nat) (g : U.Sym → Nat) := max i (max j (Finset.univ.sup g))
  have bounds (i j) (g : U.Sym → Nat) : i ≤ capacity i j g ∧ j ≤ capacity i j g ∧
      ∀ s, g s ≤ capacity i j g :=
    ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      fun s => (Finset.le_sup (Finset.mem_univ s)).trans ((le_max_right ..).trans (le_max_right ..))⟩
  let a := capacity (Fintype.card K.domain.Aux) (Fintype.card K.equality.Aux)
    (fun s => Fintype.card (K.graph s).Aux)
  let r := capacity (Fintype.card K.domain.body.Row) (Fintype.card K.equality.body.Row)
    (fun s => Fintype.card (K.graph s).body.Row)
  obtain ⟨ad,ae,ag⟩ := bounds (Fintype.card K.domain.Aux) (Fintype.card K.equality.Aux)
    (fun s => Fintype.card (K.graph s).Aux)
  obtain ⟨rd,re,rg⟩ := bounds (Fintype.card K.domain.body.Row) (Fintype.card K.equality.body.Row)
    (fun s => Fintype.card (K.graph s).body.Row)
  let G : GadgetProgram S U := ⟨K.dim,a,r,packBlock K.domain ad rd,packBlock K.equality ae re,
    fun s => packBlock (K.graph s) (ag s) (rg s)⟩
  exact ⟨G,defines_of_formulas K _ _ _ (packBlock_spec K.domain ad rd T)
    (packBlock_spec K.equality ae re T) (fun s => packBlock_spec (K.graph s) (ag s) (rg s) T),rfl⟩

end GadgetProgram
end ZhukCSP
