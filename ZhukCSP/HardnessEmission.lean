import ZhukCSP.HardnessCompiler

namespace ZhukCSP

/-- Materialize the variable addresses before returning the output atom. -/
def Atom.tabulate : Atom S V → Atom S V
  | .eq x y => .eq x y
  | .rel r v => .rel r (Vector.ofFn v).get

theorem Atom.tabulate_eq (a : Atom S V) : a.tabulate = a := by
  cases a with
  | eq => rfl
  | rel r v => apply congrArg (Atom.rel r); funext i; change (Vector.ofFn v)[i.val] = _; simp

namespace GadgetProgram
variable [Fintype A] (G : GadgetProgram (pinSig S A) U) (P : PinTable S A)

def variableCount (n m : Nat) := n*G.dim + (n+m)*G.aux + 1 + Fintype.card A

def rowCount (n m : Nat) := (n+m)*G.width + P.facts.size

def rowNumber (n m : Nat) :
    ((Fin n ⊕ Fin m) × Fin G.width) ⊕ Fin P.facts.size ≃ Fin (G.rowCount P n m) :=
  ((((finSumFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).sumCongr
    (Equiv.refl _))).trans finSumFinEquiv

def outputNumber (n m : Nat) : G.Variables n m ⊕ A ≃ Fin (G.variableCount n m) :=
  (((G.number n m).sumCongr P.label)).trans finSumFinEquiv

def emit (input : Vector (Atom U (Fin n)) m) :
    ((Fin n ⊕ Fin m) × Fin G.width) ⊕ Fin P.facts.size → Atom S (G.Variables n m ⊕ A)
  | .inl (b,k) => erasePinAtom (G.instruction input.get b k)
  | .inr i => let t := P.facts[i.val]; .rel t.1 (Sum.inr ∘ t.2)

/-- Runtime code uses fixed gadget and fact tables. Each output slot reads at
most one input row; its target scope is built by bounded-arity address arithmetic. -/
def compile (input : Vector (Atom U (Fin n)) m) :
    Vector (Atom S (Fin (G.variableCount n m))) (G.rowCount P n m) :=
  Vector.ofFn fun i => ((G.emit P input ((G.rowNumber P n m).symm i)).map
    (G.outputNumber P n m)).tabulate

private theorem pinRow {T : Template S A} [Fintype V] (I : Instance (pinSig S A) V) (i : I.Row) :
    (removePins T I).atom (.inl i) = erasePinAtom (I.atom i) := by
  cases e : I.atom i with
  | eq => simp [removePins,erasePinAtom,e]
  | rel s v => cases s <;> simp [removePins,erasePinAtom,e]

theorem emit_spec {T : Template S A} (exactP : P.Exact T) (input : Vector (Atom U (Fin n)) m)
    (s : G.Variables n m ⊕ A → A) :
    (∀ j, (G.emit P input j).eval T s) ↔ Solution T (removePins T (G.expanded input.get)) s := by
  constructor
  · intro h
    rintro (j | ⟨r,x,hx⟩)
    · rw [pinRow]; exact h (.inl j)
    · obtain ⟨i,hi,e⟩ := Array.getElem_of_mem ((exactP r x).2 hx)
      have good := h (.inr ⟨i,hi⟩)
      let ok (t : (r : S.Sym) × Tuple A (S.ar r)) := T.rel t.1 (s ∘ Sum.inr ∘ t.2)
      exact (congrArg ok e).mp good
  · intro h
    rintro (j | i)
    · have g := h (.inl j)
      rw [pinRow (T := T) (G.expanded input.get) j] at g
      exact g
    · let t := P.facts[i.val]
      have ht : T.rel t.1 t.2 := (exactP _ _).1 (Array.getElem_mem i.isLt)
      exact h (.inr ⟨t.1,t.2,ht⟩)

theorem compile_correct [Nonempty A] {T : Template S A} {E : Template U B}
    (sem : G.Defines (withPins T) E) (exactP : P.Exact T) (core : IsCore T)
    (input : Vector (Atom U (Fin n)) m) :
    Solvable T (indexedInstance (G.compile P input).get) ↔ Solvable E (indexedInstance input.get) := by
  rw [← G.expanded_correct sem input.get,← removePins_correct core]
  let e := G.outputNumber P n m
  let r := G.rowNumber P n m
  have check (s : Fin (G.variableCount n m) → A) :
      Solution T (indexedInstance (G.compile P input).get) s ↔
      Solution T (removePins T (G.expanded input.get)) (s ∘ e) := by
    rw [← G.emit_spec P exactP]
    change (∀ i : Fin (G.rowCount P n m), ((G.compile P input)[i.val]).eval T s) ↔ _
    simp only [compile,Vector.getElem_ofFn,Atom.tabulate_eq,Atom.eval_map]
    exact ⟨fun h j => by simpa [r,e] using h (r j),fun h i => h (r.symm i)⟩
  constructor
  · rintro ⟨s,hs⟩; exact ⟨_,(check s).1 hs⟩
  · rintro ⟨v,hv⟩
    refine ⟨v ∘ e.symm,(check _).2 ?_⟩
    rwa [show (v ∘ e.symm) ∘ e = v from funext (fun j => by simp)]

/-- One write for the relation/equality tag and one per variable address. -/
def atomWrites : Atom S V → Nat
  | .eq _ _ => 3
  | .rel r _ => 1 + S.ar r

def writeCost (out : Vector (Atom S V) m) := (out.toList.map atomWrites).sum

theorem compile_write_bound (input : Vector (Atom U (Fin n)) m) :
    writeCost (G.compile P input) ≤ G.rowCount P n m * (3 + Finset.univ.sup S.ar) := by
  let cost := @atomWrites S (Fin (G.variableCount n m))
  have per (c) : cost c ≤ 3 + Finset.univ.sup S.ar := by
    cases c with
    | eq => exact Nat.le_add_right ..
    | rel s _ => have := Finset.le_sup (f := S.ar) (Finset.mem_univ s); dsimp [cost,atomWrites]; omega
  have bound (l : List (Atom S (Fin (G.variableCount n m)))) :
      (l.map cost).sum ≤ l.length * (3 + Finset.univ.sup S.ar) := by
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (per c) ih).trans_eq (Nat.add_comm ..)
  simpa [writeCost,cost] using bound (G.compile P input).toList

end GadgetProgram
end ZhukCSP
