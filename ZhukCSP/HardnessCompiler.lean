import ZhukCSP.HardnessProgram
import ZhukCSP.Reductions

namespace ZhukCSP
namespace GadgetProgram

variable (G : GadgetProgram S U)

abbrev Variables (n m : Nat) :=
  ((Fin n × Fin G.dim) ⊕ ((Fin n ⊕ Fin m) × Fin G.aux)) ⊕ Fin 1

def number (n m : Nat) : G.Variables n m ≃ Fin (n*G.dim + (n+m)*G.aux + 1) := by
  let blocks := ((@finSumFinEquiv n m).prodCongr (Equiv.refl (Fin G.aux))).trans finProdFinEquiv
  let vars := ((@finProdFinEquiv n G.dim).sumCongr blocks).trans finSumFinEquiv
  exact (vars.sumCongr (Equiv.refl _)).trans finSumFinEquiv

def address (b : Fin n ⊕ Fin m) : (Fin n × Fin G.dim) ⊕ Fin G.aux → G.Variables n m
  | .inl v => .inl (.inl v)
  | .inr j => .inl (.inr (b,j))

def instruction (rows : Fin m → Atom U (Fin n)) (b : Fin n ⊕ Fin m) (k : Fin G.width) :
    Atom S (G.Variables n m) :=
  match G.slot rows b k with
  | none => .eq (.inr 0) (.inr 0)
  | some c => c.map (G.address b)

def expanded (rows : Fin m → Atom U (Fin n)) : Instance S (G.Variables n m) :=
  { Row := (Fin n ⊕ Fin m) × Fin G.width, atom := fun ⟨b,k⟩ => G.instruction rows b k }

theorem instruction_spec (rows : Fin m → Atom U (Fin n)) (b : Fin n ⊕ Fin m) (k : Fin G.width)
    (T : Template S A) (s : G.Variables n m → A) :
    (G.instruction rows b k).eval T s ↔ slotEval T (s ∘ G.address b) (G.block rows b).code[k.val] := by
  rw [instruction,← slot_eq]
  cases G.slot rows b k with
  | none => exact iff_true_intro rfl
  | some c => exact Atom.eval_map ..

theorem expanded_correct [Nonempty A] {T : Template S A} {E : Template U B}
    (sem : G.Defines T E) (rows : Fin m → Atom U (Fin n)) :
    Solvable T (G.expanded rows) ↔ Solvable E (indexedInstance rows) := by
  rw [← sem rows]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨fun v => s (.inl (.inl v)),fun b => ⟨fun j => s (.inl (.inr (b,j))),fun k => ?_⟩⟩
    have h := (G.instruction_spec rows b k T s).1 (hs (b,k))
    convert h using 2
    funext z; cases z <;> rfl
  · rintro ⟨s,h⟩
    choose w hw using h
    let v : G.Variables n m → A := Sum.elim (Sum.elim s (fun ⟨b,j⟩ => w b j))
      (fun _ => Classical.choice (inferInstance : Nonempty A))
    refine ⟨v,fun ⟨b,k⟩ => (G.instruction_spec rows b k T v).2 ?_⟩
    convert hw b k using 2
    funext z; cases z <;> rfl

end GadgetProgram

/-- Fixed numbering of the template and array of its positive atomic facts. -/
structure PinTable (S : Signature) (A : Type) [Fintype A] where
  label : A ≃ Fin (Fintype.card A)
  facts : Array ((r : S.Sym) × Tuple A (S.ar r))

def PinTable.Exact [Fintype A] (P : PinTable S A) (T : Template S A) :=
  ∀ r x, ⟨r,x⟩ ∈ P.facts ↔ T.rel r x

theorem exists_pinTable_bounded [Fintype A] (T : Template S A) : ∃ P : PinTable S A,
    P.Exact T ∧ P.facts.size ≤ ∑ r : S.Sym, Fintype.card A ^ S.ar r := by
  classical
  let e := Fintype.equivFin (Fact T)
  let facts := Array.ofFn (fun i => (⟨(e.symm i).1,(e.symm i).2.val⟩ : (r : S.Sym) × Tuple A (S.ar r)))
  refine ⟨⟨Fintype.equivFin A,facts⟩,fun r x => ?_,?_⟩
  swap
  · simp only [facts,Array.size_ofFn,Fintype.card_sigma]
    apply Finset.sum_le_sum
    intro r _
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Tuple])
  change _ ∈ Array.ofFn _ ↔ _
  rw [Array.mem_ofFn]
  constructor
  · rintro ⟨i,h⟩
    cases h
    exact (e.symm i).2.property
  · intro h
    exact ⟨e ⟨r,x,h⟩,by rw [e.symm_apply_apply]⟩

theorem exists_pinTable [Fintype A] (T : Template S A) : ∃ P : PinTable S A, P.Exact T := by
  obtain ⟨P,h,_⟩ := exists_pinTable_bounded T
  exact ⟨P,h⟩

def erasePinAtom [Fintype A] : Atom (pinSig S A) V → Atom S (V ⊕ A)
  | .eq x y => .eq (.inl x) (.inl y)
  | .rel (.inl r) v => .rel r (Sum.inl ∘ v)
  | .rel (.inr a) v => .eq (.inl (v (0 : Fin 1))) (.inr a)

end ZhukCSP
