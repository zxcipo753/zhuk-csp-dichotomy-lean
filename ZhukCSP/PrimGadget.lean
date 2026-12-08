import ZhukCSP.PrimVector
import ZhukCSP.PrimVerifier
import ZhukCSP.Hardness

namespace ZhukCSP.Stored
open PolyExplicit
variable {S : Signature}

/-- An instruction with an output tag and a stored operand for each scope position. -/
inductive Form (symbols : Fin t ≃ S.Sym) (V : Type) where
  | eq (x y : V)
  | rel (i : Fin t) (args : Vector V (S.ar (symbols i)))

def Form.atom {symbols : Fin t ≃ S.Sym} : Form symbols V → Atom S V
  | .eq x y => .eq x y
  | .rel i args => .rel (symbols i) args.get

/-- Used only to construct the fixed instruction table. -/
def freeze (symbols : Fin t ≃ S.Sym) (a : Atom S V) : Form symbols V :=
  match a with
  | .eq x y => .eq x y
  | .rel s f =>
    let i := symbols.symm s
    .rel i (Vector.ofFn (fun j => f (Fin.cast (congrArg S.ar (symbols.apply_symm_apply s)) j)))

theorem freeze_atom (symbols : Fin t ≃ S.Sym) (a : Atom S V) : (freeze symbols a).atom = a := by
  cases a with
  | eq => rfl
  | rel s f =>
    have pack (r s : S.Sym) (h : r = s) (g : Tuple V (S.ar s)) :
        Atom.rel r (Vector.ofFn (fun j => g (Fin.cast (congrArg S.ar h) j))).get = Atom.rel s g := by
      subst s
      exact congrArg (Atom.rel r) (funext (get_ofFn g))
    exact pack _ _ (symbols.apply_symm_apply s) f

def Form.emit {symbols : Fin t ≃ S.Sym} (f : V → Prim (Fin n)) (a : Form symbols V) :
    Prim (Row symbols n) := do
  let _ ← Prim.tag
  match a with
  | .eq x y =>
    let u ← Prim.call fun _ => f x
    let v ← Prim.call fun _ => f y
    let _ ← Prim.tag
    let a ← Prim.load u
    let b ← Prim.load v
    return .eq a b
  | .rel i args =>
    let len ← Prim.length args
    let v ← Prim.tabulate len.val (fun j =>
      Prim.seq (Prim.read args (Fin.cast len.property j)) fun x => Prim.call fun _ => f x)
    let _ ← Prim.tag
    Prim.seqEq (Prim.load i) fun j h =>
      Prim.ret (.rel j (v.cast (len.property.trans (congrArg (fun a => S.ar (symbols a)) h.symm))))

theorem Form.emit_atom {symbols : Fin t ≃ S.Sym} (f : V → Prim (Fin n)) (a : Form symbols V) :
    (a.emit f).1.atom = a.atom.map (fun x => (f x).1) := by
  cases a with
  | eq => rfl
  | rel i args =>
    apply congrArg (Atom.rel _)
    funext j
    let len := (Prim.length args).1
    let g (j : Fin len.val) := Prim.seq (Prim.read args (Fin.cast len.property j)) fun x => Prim.call fun _ => f x
    exact Prim.tabulate_get g (Fin.cast len.property.symm j)

def emissionBound (S : Signature) (B : Nat) := 7 + 2*B + (Finset.univ.sup S.ar)*(B+7)

theorem Form.emit_cost {symbols : Fin t ≃ S.Sym} (f : V → Prim (Fin n)) (B : Nat)
    (hb : ∀ x, (f x).2 ≤ B) (a : Form symbols V) : (a.emit f).2 ≤ emissionBound S B := by
  cases a with
  | eq x y =>
    have hx := hb x
    have hy := hb y
    change 1 + ((1+(f x).steps)+((1+(f y).steps)+3)) ≤ _
    unfold emissionBound
    omega
  | rel i args =>
    let len := (Prim.length args).1
    let g (j : Fin len.val) := Prim.seq (Prim.read args (Fin.cast len.property j)) fun x => Prim.call fun _ => f x
    have h := Prim.tabulate_cost g (2+B) (fun j => by
      change 1+(1+(f (args.get (Fin.cast len.property j))).steps) ≤ _
      have := hb (args.get (Fin.cast len.property j))
      omega)
    have ar : len.val ≤ Finset.univ.sup S.ar := by
      change args.toArray.size ≤ _
      rw [args.size_toArray]
      exact Finset.le_sup (Finset.mem_univ _)
    have large := Nat.mul_le_mul_right (B+7) ar
    change 1+(1+((Prim.tabulate len.val g).steps+2)) ≤ _
    unfold emissionBound
    rw [show 2+B+5 = B+7 by omega] at h
    omega

inductive Operand (d a p : Nat) where
  | arg (column : Fin 3) (digit : Fin d)
  | aux (slot : Fin a)
  | dummy
  | pin (key : Fin p)

/-- The stored arguments of a domain, equality, or signed clause block. -/
inductive Source (n : Nat) where
  | dom (v : Fin n)
  | eq (x y : Fin n)
  | rel (v : Vector (Fin n) 3)

def Source.get (s : Source n) (i : Fin 3) : Prim (Fin n) := do
  let _ ← Prim.tag
  match s with
  | .dom v => Prim.load v
  | .eq x y =>
    let first ← Prim.equal i 0
    Prim.branch first (fun _ => Prim.load x) (fun _ => Prim.load y)
  | .rel v => Prim.read v i

theorem Source.get_cost (s : Source n) (i : Fin 3) : (s.get i).2 ≤ 4 := by
  cases s with
  | dom => change 2 ≤ 4; decide
  | rel => change 2 ≤ 4; decide
  | eq x y =>
    change 1+(1+(Prim.branch _ _ _).steps) ≤ _
    cases (Prim.equal i 0).1 <;> exact Nat.le_refl 4

/-- All offsets are computed once and stored as bounded words. -/
structure Layout (n m d a p : Nat) where
  blocks : Nat
  blocks_eq : blocks = n+m
  auxStart : Nat
  aux_eq : auxStart = n*d
  dummy : Nat
  dummy_eq : dummy = n*d + (n+m)*a
  pins : Nat
  pins_eq : pins = n*d + (n+m)*a + 1

def layout (n m d a p : Nat) : Prim (Layout n m d a p) :=
  Prim.seqEq (Prim.add n m) fun b hb =>
  Prim.seqEq (Prim.mul n d) fun u hu =>
  Prim.seqEq (Prim.mul b a) fun l hl =>
  Prim.seqEq (Prim.add u l) fun z hz =>
  Prim.seqEq (Prim.add z 1) fun c hc =>
  Prim.ret ⟨b, hb, u, hu, z, by change z = u+l at hz; simpa [hu,hl,hb,Prim.add,Prim.mul] using hz,
    c, by change c = z+1 at hc; simpa [hz,hu,hl,hb,Prim.add,Prim.mul] using hc⟩

abbrev slots (n m d a p : Nat) := n*d + (n+m)*a + 1 + p

def Layout.offset (L : Layout n m d a p) (s : Source n) (b : Fin (n+m)) (op : Operand d a p) : Prim Nat := do
  let _ ← Prim.tag
  match op with
  | .arg j digit =>
    let x ← s.get j
    let k ← Prim.mul d x.val
    Prim.add digit.val k
  | .aux j =>
    let k ← Prim.mul a b.val
    let pos ← Prim.add j.val k
    Prim.add L.auxStart pos
  | .dummy => return L.dummy
  | .pin key => Prim.add L.pins key.val

private theorem offset_lt (L : Layout n m d a p) (s : Source n) (b : Fin (n+m)) (op : Operand d a p) :
    (L.offset s b op).1 < slots n m d a p := by
  cases op with
  | arg j digit =>
    have t := (finProdFinEquiv ((s.get j).1,digit)).isLt
    change digit.val + d*(s.get j).1.val < n*d at t
    exact t.trans_le (by unfold slots; omega)
  | aux j =>
    have t := (finProdFinEquiv (b,j)).isLt
    change j.val + a*b.val < (n+m)*a at t
    change L.auxStart + (j.val + a*b.val) < _
    rw [L.aux_eq]
    unfold slots
    omega
  | dummy =>
    change L.dummy < _
    rw [L.dummy_eq]
    unfold slots
    omega
  | pin key =>
    change L.pins + key.val < _
    rw [L.pins_eq]
    exact Nat.add_lt_add_left key.isLt _

def Layout.address (L : Layout n m d a p) (s : Source n) (b : Fin (n+m)) (op : Operand d a p) :
    Prim (Fin (slots n m d a p)) :=
  Prim.seqEq (L.offset s b op) fun x h => Prim.ret ⟨x, h ▸ offset_lt L s b op⟩

theorem Layout.address_cost (L : Layout n m d a p) (s : Source n) (b : Fin (n+m)) (op : Operand d a p) :
    (L.address s b op).2 ≤ 7 := by
  cases op with
  | arg j digit =>
    have := s.get_cost j
    change 1+((s.get j).steps+(1+1))+0 ≤ 7
    omega
  | aux => change 4 ≤ 7; decide
  | dummy => change 1 ≤ 7; decide
  | pin => change 2 ≤ 7; decide

end ZhukCSP.Stored
