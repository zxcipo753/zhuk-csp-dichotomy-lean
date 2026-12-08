import ZhukCSP.PrimReduction

namespace ZhukCSP.Stored
open PolyExplicit
variable {S : Signature} {symbols : Fin t ≃ S.Sym} {cs : Fin u ≃ clauseSig.Sym}
variable [Fintype A]

private def nameOperand (pack : X → Fin 3 × Fin d) : X ⊕ Fin a → Operand d a p
  | .inl x => .arg (pack x).1 (pack x).2
  | .inr j => .aux j

def freezeSlot (symbols : Fin t ≃ S.Sym) (P : PinTable S A) (pack : X → Fin 3 × Fin d) :
    Option (Atom (pinSig S A) (X ⊕ Fin a)) → Form symbols (Operand d a (Fintype.card A))
  | none => .eq .dummy .dummy
  | some c => freeze symbols ((erasePinAtom c).map (Sum.elim (nameOperand pack) (Operand.pin ∘ P.label)))

def freezeCompiler (symbols : Fin t ≃ S.Sym) (cs : Fin u ≃ clauseSig.Sym)
    (G : GadgetProgram (pinSig S A) clauseSig) (P : PinTable S A) : Compiler symbols cs where
  dim := G.dim
  aux := G.aux
  width := G.width
  pins := Fintype.card A
  factCount := P.facts.size
  domain := G.dom.code.map (freezeSlot symbols P (fun j => (0,j)))
  equality := G.eqn.code.map (freezeSlot symbols P (fun z => (if z.1 then 1 else 0,z.2)))
  relation := Vector.ofFn (fun i => (G.rel (cs i)).code.map (freezeSlot symbols P id))
  facts := Vector.ofFn fun i =>
    let f := P.facts[i.val]
    freeze symbols (.rel f.1 (P.label ∘ f.2))

private theorem get_map (f : X → Y) (v : Vector X k) (i : Fin k) :
    (v.map f).get i = f (v.get i) := by
  change (v.map f)[i.val] = _
  rw [Vector.getElem_map]
  rfl

private theorem frozen_slot (symbols : Fin t ≃ S.Sym) (G : GadgetProgram (pinSig S A) clauseSig)
    (P : PinTable S A) (b : Fin n ⊕ Fin m) (s : Source n)
    (pack : X → Fin 3 × Fin G.dim) (actual : X → Fin n × Fin G.dim)
    (link : ∀ x, ((s.get (pack x).1).1, (pack x).2) = actual x)
    (op : Option (Atom (pinSig S A) (X ⊕ Fin G.aux))) :
    let L := (layout n m G.dim G.aux (Fintype.card A)).1
    ((freezeSlot symbols P pack op).emit (L.address s (finSumFinEquiv b))).1.atom =
      (erasePinAtom (match op.map (Atom.map (Sum.map actual id)) with
        | none => .eq (.inr 0) (.inr 0)
        | some c => c.map (G.address b))).map (G.outputNumber P n m) := by
  let L := (layout n m G.dim G.aux (Fintype.card A)).1
  let addr := L.address s (finSumFinEquiv b)
  have loc (x : X ⊕ Fin G.aux) :
      (addr (nameOperand pack x)).1 =
        G.outputNumber P n m (.inl (G.address b (Sum.map actual id x))) := by
    cases x with
    | inl x =>
      apply Fin.ext
      change (finProdFinEquiv ((s.get (pack x).1).1,(pack x).2)).val =
        (finProdFinEquiv (actual x)).val
      rw [link]
    | inr => rfl
  have pin (z : A) : (addr (.pin (P.label z))).1 = G.outputNumber P n m (.inr z) := rfl
  change ((freezeSlot symbols P pack op).emit addr).1.atom = _
  rw [Form.emit_atom]
  cases op with
  | none => rfl
  | some c =>
    simp only [freezeSlot, freeze_atom, Option.map_some]
    cases c with
    | eq x y => exact congrArg₂ Atom.eq (loc x) (loc y)
    | rel r v =>
      cases r with
      | inl r => exact congrArg (Atom.rel r) (funext (fun i => loc (v i)))
      | inr z => exact congrArg₂ Atom.eq (loc (v (0 : Fin 1))) (pin z)

private theorem eq_source (x y : Fin n) (z : Bool × Fin d) :
    (((Source.eq x y).get (if z.1 then 1 else 0)).1,z.2) =
      (if z.1 then y else x,z.2) := by cases z with | mk b j => cases b <;> rfl

private theorem at_address (v : Vector X l) (i : Fin l) {j} (ij : i.val = j)
    {h : j < l} {y : X} (atj : v[j] = y) : v.get i = y :=
  (congrArg v.get (show i = ⟨j,h⟩ from Fin.ext ij)).trans atj

set_option backward.isDefEq.respectTransparency false in
/-- Agreement on the three kinds of output slots, including the pin gadget's
fixed facts. No input-dependent semantic atom is consulted by the compiler. -/
theorem frozen_emits (symbols : Fin t ≃ S.Sym) (cs : Fin u ≃ clauseSig.Sym)
    (G : GadgetProgram (pinSig S A) clauseSig) (P : PinTable S A)
    (xs : Vector (Row cs n) m) :
    let K := freezeCompiler symbols cs G P
    let order := (G.rowNumber P n m).trans (finCongr (show G.rowCount P n m = K.rows n m by
      change (n+m)*G.width+P.facts.size = n*G.width+m*G.width+P.facts.size; rw [Nat.add_mul]))
    ∀ j, ((K.compile xs).1.get (order j)).atom =
      ((G.emit P (xs.map Row.atom) j).map (G.outputNumber P n m)) := by
  let K := freezeCompiler symbols cs G P
  let L := (layout n m G.dim G.aux (Fintype.card A)).1
  let order := (G.rowNumber P n m).trans (finCongr (show G.rowCount P n m = K.rows n m by
    change (n+m)*G.width+P.facts.size = n*G.width+m*G.width+P.facts.size; rw [Nat.add_mul]))
  change ∀ j, ((K.compile xs).1.get (order j)).atom = _
  rintro (⟨v | i,j⟩ | i)
  · have pos : (order (.inl (.inl v,j))).val = v.val*K.width+j.val := by
      change j.val+G.width*v.val = v.val*G.width+j.val
      ac_rfl
    refine (congrArg Row.atom (at_address _ _ pos (K.compiled_dom xs v j))).trans ?_
    change (Form.emit _ ((G.dom.code.map (freezeSlot symbols P (fun k => (0,k)))).get j)).1.atom = _
    rw [get_map]
    dsimp only [K, freezeCompiler, GadgetProgram.emit, GadgetProgram.instruction, GadgetProgram.slot]
    have reuse := frozen_slot (m := m) symbols G P (.inl v) (.dom v) (fun k => (0,k)) (fun k => (v,k))
      (fun _ => rfl) (G.dom.code.get j)
    refine reuse.trans ?_
    cases raw : G.dom.code[j.val] <;> simp [show G.dom.code.get j = G.dom.code[j.val] from rfl, raw]
  · have pos : (order (.inl (.inr i,j))).val = n*K.width+(i.val*K.width+j.val) := by
      change j.val+G.width*(n+i.val) = n*G.width+(i.val*G.width+j.val)
      ring
    refine (congrArg Row.atom (at_address _ _ pos (K.compiled_input xs i j))).trans ?_
    change (K.fromRow L (shifted n i).1 (xs.get i) j).1.atom = _
    simp only [GadgetProgram.emit, GadgetProgram.instruction, GadgetProgram.slot, get_map]
    cases h : xs.get i with
    | eq x y =>
      change (Form.emit _ ((G.eqn.code.map (freezeSlot symbols P (fun z => (if z.1 then 1 else 0,z.2)))).get j)).1.atom = _
      rw [get_map]
      dsimp only [K, L, freezeCompiler, Row.atom]
      have reuse := frozen_slot (n := n) symbols G P (.inr i) (.eq x y) (fun z => (if z.1 then 1 else 0,z.2))
        (fun z => (if z.1 then y else x,z.2)) (eq_source x y) (G.eqn.code.get j)
      refine reuse.trans ?_
      cases raw : G.eqn.code[j.val] <;> simp [show G.eqn.code.get j = G.eqn.code[j.val] from rfl, raw]
    | rel r v =>
      change (Form.emit _ (((Vector.ofFn (fun q => (G.rel (cs q)).code.map (freezeSlot symbols P id))).get r).get j)).1.atom = _
      erw [get_ofFn, get_map]
      dsimp only [K, L, freezeCompiler, Row.atom]
      have reuse := frozen_slot (n := n) symbols G P (.inr i) (.rel v) id (fun z => (v.get z.1,z.2))
        (fun _ => rfl) ((G.rel (cs r)).code.get j)
      refine reuse.trans ?_
      cases raw : (G.rel (cs r)).code[j.val] <;> simp [show (G.rel (cs r)).code.get j = (G.rel (cs r)).code[j.val] from rfl, raw]
      rfl
  · have pos : (order (.inr i)).val = n*K.width+m*K.width+i.val := by
      change (n+m)*G.width+i.val = n*G.width+m*G.width+i.val
      rw [Nat.add_mul]
    refine (congrArg Row.atom (at_address _ _ pos (K.compiled_fact xs i))).trans ?_
    change (Form.emit _ ((Vector.ofFn (fun i : Fin P.facts.size => freeze symbols (.rel P.facts[i.val].1 (P.label ∘ P.facts[i.val].2)))).get i)).1.atom = _
    erw [get_ofFn, Form.emit_atom, freeze_atom]
    rfl

theorem frozen_correct (symbols : Fin t ≃ S.Sym) (cs : Fin u ≃ clauseSig.Sym)
    (G : GadgetProgram (pinSig S A) clauseSig) (P : PinTable S A)
    (xs : Vector (Row cs n) m) (T : Template S B) :
    Solvable T (instanceOf ((freezeCompiler symbols cs G P).compile xs).1) ↔
      Solvable T (indexedInstance (G.compile P (xs.map Row.atom)).get) := by
  let K := freezeCompiler symbols cs G P
  let old := G.rowNumber P n m
  let same : G.rowCount P n m = K.rows n m := by
    change (n+m)*G.width+P.facts.size = n*G.width+m*G.width+P.facts.size
    rw [Nat.add_mul]
  let order := old.trans (finCongr same)
  have emit := frozen_emits symbols cs G P xs
  change ∀ j, ((K.compile xs).1.get (order j)).atom = _ at emit
  have oldrow (j) : (G.compile P (xs.map Row.atom)).get (old j) =
      ((G.emit P (xs.map Row.atom) j).map (G.outputNumber P n m)) := by
    change (Vector.ofFn _).get (old j) = _
    rw [get_ofFn, Atom.tabulate_eq]
    simp [old]
  apply exists_congr
  intro s
  change (∀ j, (((K.compile xs).1.get j).atom).eval T s) ↔ ∀ j, ((G.compile P _).get j).eval T s
  constructor
  · intro h i
    have h' := h (order (old.symm i))
    rw [emit, ← oldrow, old.apply_symm_apply] at h'
    exact h'
  · intro h i
    have h' := h (old (order.symm i))
    rw [oldrow, ← emit, order.apply_symm_apply] at h'
    exact h'

end ZhukCSP.Stored
