import ZhukCSP.PrimGadget

namespace ZhukCSP.Stored
open PolyExplicit

variable {S : Signature} {symbols : Fin t ≃ S.Sym} {cs : Fin u ≃ clauseSig.Sym}

structure Compiler (symbols : Fin t ≃ S.Sym) (cs : Fin u ≃ clauseSig.Sym) where
  dim : Nat
  aux : Nat
  width : Nat
  pins : Nat
  factCount : Nat
  domain : Vector (Form symbols (Operand dim aux pins)) width
  equality : Vector (Form symbols (Operand dim aux pins)) width
  relation : Vector (Vector (Form symbols (Operand dim aux pins)) width) u
  facts : Vector (Form symbols (Fin pins)) factCount

def shifted (n : Nat) (i : Fin m) : Prim (Fin (n+m)) :=
  Prim.seqEq (Prim.add n i.val) fun x h => Prim.ret ⟨x, h ▸ Nat.add_lt_add_left i.isLt n⟩

namespace Compiler
variable (K : Compiler symbols cs)

abbrev varCount (n m : Nat) := slots n m K.dim K.aux K.pins
abbrev rows (n m : Nat) := (n*K.width+m*K.width)+K.factCount

def domRow (L : Layout n m K.dim K.aux K.pins) (v : Fin n) (j : Fin K.width) :
    Prim (Row symbols (K.varCount n m)) := do
  let op ← Prim.read K.domain j
  op.emit (L.address (.dom v) (Fin.castAdd m v))

def fromRow (L : Layout n m K.dim K.aux K.pins) (b : Fin (n+m)) (row : Row cs n) (j : Fin K.width) :
    Prim (Row symbols (K.varCount n m)) := do
  match row with
  | .eq x y =>
    let op ← Prim.read K.equality j
    op.emit (L.address (.eq x y) b)
  | .rel r args =>
    let table ← Prim.readOperand K.relation r
    let op ← Prim.read table j
    op.emit (L.address (.rel args) b)

def inputRow (L : Layout n m K.dim K.aux K.pins) (xs : Vector (Row cs n) m) (i : Fin m) (j : Fin K.width) :
    Prim (Row symbols (K.varCount n m)) := do
  let row ← Prim.read xs i
  let b ← shifted n i
  let _ ← Prim.tag
  K.fromRow L b row j

def factRow (L : Layout n m K.dim K.aux K.pins) (i : Fin K.factCount) :
    Prim (Row symbols (K.varCount n m)) := do
  let op ← Prim.read K.facts i
  op.emit (fun j => Prim.seqEq (Prim.add L.pins j.val) fun z h =>
    Prim.ret ⟨z, by rw [show z = L.pins+j.val from h, L.pins_eq]; exact Nat.add_lt_add_left j.isLt _⟩)

theorem domRow_cost (L : Layout n m K.dim K.aux K.pins) (v : Fin n) (j : Fin K.width) :
    (K.domRow L v j).2 ≤ 1+emissionBound S 7 :=
  Nat.add_le_add_left ((K.domain.get j).emit_cost _ 7 (L.address_cost (.dom v) (Fin.castAdd m v))) 1

theorem inputRow_cost (L : Layout n m K.dim K.aux K.pins) (xs : Vector (Row cs n) m) (i : Fin m) (j : Fin K.width) :
    (K.inputRow L xs i j).2 ≤ 6+emissionBound S 7 := by
  change 1+(1+(1+(match xs.get i with
    | .eq x y => (Prim.read K.equality j).seq fun op => op.emit (L.address (.eq x y) (shifted n i).1)
    | .rel r args => (Prim.readOperand K.relation r).seq fun t => (Prim.read t j).seq fun op =>
      op.emit (L.address (.rel args) (shifted n i).1)).steps)) ≤ _
  cases xs.get i with
  | eq x y =>
    have hb := (K.equality.get j).emit_cost _ 7 (L.address_cost (.eq x y) (shifted n i).1)
    change 1+(1+(1+(1+((K.equality.get j).emit (L.address (.eq x y) (shifted n i).1)).steps))) ≤ _
    omega
  | rel r args =>
    have hb := ((K.relation.get r).get j).emit_cost _ 7 (L.address_cost (.rel args) (shifted n i).1)
    change 1+(1+(1+(2+(1+(((K.relation.get r).get j).emit (L.address (.rel args) (shifted n i).1)).steps)))) ≤ _
    omega

theorem factRow_cost (L : Layout n m K.dim K.aux K.pins) (i : Fin K.factCount) :
    (K.factRow L i).2 ≤ 1+emissionBound S 1 :=
  Nat.add_le_add_left ((K.facts.get i).emit_cost _ 1 (fun _ => Nat.le_refl 1)) 1

/-- The two nested loops emit domain and input blocks in row-major order.
The second loop's array is copied once, then the fixed fact rows are appended. -/
def compile (xs : Vector (Row cs n) m) : Prim (Vector (Row symbols (K.varCount n m)) (K.rows n m)) := do
  let L ← layout n m K.dim K.aux K.pins
  let dom ← Prim.blocks K.width (K.domRow L) n (Nat.le_refl n)
  let ins ← Prim.blocks K.width (K.inputRow L xs) m (Nat.le_refl m)
  let len ← Prim.length ins
  let joined ← Prim.extend dom (Prim.read ins) len.val (Nat.le_of_eq len.property)
  let facts ← Prim.length K.facts
  let out ← Prim.extend (joined.cast (congrArg (n*K.width+·) len.property)) (K.factRow L)
    facts.val (Nat.le_of_eq facts.property)
  return out.cast (congrArg (n*K.width+m*K.width+·) facts.property)

theorem compiled_dom (xs : Vector (Row cs n) m) (i : Fin n) (j : Fin K.width) :
    (K.compile xs).1[i.val*K.width+j.val]'(by
      have h := Nat.mul_le_mul_right K.width i.isLt
      rw [Nat.succ_mul] at h; unfold rows; omega) =
    (K.domRow (layout n m K.dim K.aux K.pins).1 i j).1 := by
  let L := (layout n m K.dim K.aux K.pins).1
  let dom := (Prim.blocks K.width (K.domRow L) n (Nat.le_refl n)).1
  let ins := (Prim.blocks K.width (K.inputRow L xs) m (Nat.le_refl m)).1
  have hi : i.val*K.width+j.val < n*K.width := by
    have h := Nat.mul_le_mul_right K.width i.isLt
    rw [Nat.succ_mul] at h; omega
  have h := Prim.extend_left dom (Prim.read ins) ins.toArray.size (Nat.le_of_eq ins.size_toArray) ⟨_,hi⟩
  let joined := (Prim.extend dom (Prim.read ins) ins.toArray.size (Nat.le_of_eq ins.size_toArray)).1
  have front := Prim.extend_left (joined.cast (congrArg (n*K.width+·) ins.size_toArray)) (K.factRow L)
    K.facts.toArray.size (Nat.le_of_eq K.facts.size_toArray) ⟨i.val*K.width+j.val, by omega⟩
  exact front.trans (h.trans (Prim.blocks_get _ _ _ i i.isLt j))

theorem compiled_input (xs : Vector (Row cs n) m) (i : Fin m) (j : Fin K.width) :
    (K.compile xs).1[n*K.width+(i.val*K.width+j.val)]'(by
      have h := Nat.mul_le_mul_right K.width i.isLt
      rw [Nat.succ_mul] at h; unfold rows; omega) =
    (K.inputRow (layout n m K.dim K.aux K.pins).1 xs i j).1 := by
  let L := (layout n m K.dim K.aux K.pins).1
  let dom := (Prim.blocks K.width (K.domRow L) n (Nat.le_refl n)).1
  let ins := (Prim.blocks K.width (K.inputRow L xs) m (Nat.le_refl m)).1
  have hi : i.val*K.width+j.val < m*K.width := by
    have h := Nat.mul_le_mul_right K.width i.isLt
    rw [Nat.succ_mul] at h; omega
  let u : Fin (m*K.width) := ⟨_,hi⟩
  have h := Prim.extend_right dom (Prim.read ins) ins.toArray.size (Nat.le_of_eq ins.size_toArray)
    u (ins.size_toArray.symm ▸ hi)
  let joined := (Prim.extend dom (Prim.read ins) ins.toArray.size (Nat.le_of_eq ins.size_toArray)).1
  have front := Prim.extend_left (joined.cast (congrArg (n*K.width+·) ins.size_toArray)) (K.factRow L)
    K.facts.toArray.size (Nat.le_of_eq K.facts.size_toArray) ⟨n*K.width+(i.val*K.width+j.val), by omega⟩
  exact front.trans (h.trans (Prim.blocks_get _ _ _ i i.isLt j))

theorem compiled_fact (xs : Vector (Row cs n) m) (i : Fin K.factCount) :
    (K.compile xs).1[n*K.width+m*K.width+i.val]'(by unfold rows; omega) =
    (K.factRow (layout n m K.dim K.aux K.pins).1 i).1 := by
  apply Prim.extend_right
  exact (Prim.length K.facts).1.property.symm ▸ i.isLt

def coefficient := 20 + K.width*(emissionBound S 7+18) + K.factCount*(emissionBound S 1+6)

theorem compile_cost (xs : Vector (Row cs n) m) :
    (K.compile xs).2 ≤ K.coefficient*(n+m+1) := by
  let L := (layout n m K.dim K.aux K.pins).1
  let dom := Prim.blocks K.width (K.domRow L) n (Nat.le_refl n)
  let ins := Prim.blocks K.width (K.inputRow L xs) m (Nat.le_refl m)
  let joined := Prim.extend dom.1 (Prim.read ins.1) ins.1.toArray.size (Nat.le_of_eq ins.1.size_toArray)
  let front := joined.1.cast (congrArg (n*K.width+·) ins.1.size_toArray)
  let facts := Prim.extend front (K.factRow L) K.facts.toArray.size (Nat.le_of_eq K.facts.size_toArray)
  have b₁ := Prim.blocks_cost _ n (Nat.le_refl n) _ (K.domRow_cost L)
  have b₂ := Prim.blocks_cost _ m (Nat.le_refl m) _ (K.inputRow_cost L xs)
  have b₃ := Prim.extend_cost dom.1 (Prim.read ins.1) _ (Nat.le_of_eq ins.1.size_toArray) 1 (fun _ => Nat.le_refl 1)
  have b₄ := Prim.extend_cost front (K.factRow L) _ (Nat.le_of_eq K.facts.size_toArray) _ (K.factRow_cost L)
  change dom.steps ≤ _ at b₁
  change ins.steps ≤ _ at b₂
  change joined.steps ≤ _ at b₃
  change facts.steps ≤ _ at b₄
  conv at b₃ => rhs; rw [ins.1.size_toArray]
  conv at b₄ => rhs; rw [K.facts.size_toArray]
  change 5+(dom.steps+(ins.steps+(1+(joined.steps+(1+(facts.steps+0)))))) ≤ _
  unfold coefficient
  nlinarith only [b₁,b₂,b₃,b₄,
    Nat.zero_le (K.width*n), Nat.zero_le (K.factCount*(emissionBound S 1+6)*n),
    Nat.zero_le (K.factCount*(emissionBound S 1+6)*m), Nat.zero_le (K.width*(emissionBound S 7+18))]

end Compiler
end ZhukCSP.Stored
