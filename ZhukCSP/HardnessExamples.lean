import ZhukCSP.Hardness

namespace ZhukCSP.HardnessExample

private def varId : GateVar → Fin 11
  | .zero => 0
  | .one => 1
  | .opposite i => ⟨2+i.val,by omega⟩
  | .select i => ⟨5+i.val,by omega⟩
  | .slack i => ⟨8+i.val,by omega⟩

private def gateRows : Fin 8 → GateRow :=
  ![.pin,.chooseOne,.negate 0,.negate 1,.negate 2,.imply 0,.imply 1,.imply 2]

private def clauseBlock (bad : Tuple Bool 3) : BlockTable (pinSig oneThreeSig Bool) (Fin 3 × Fin 1) 11 8 :=
  ⟨Vector.ofFn fun i => match (clauseGadget bad).body.atom (gateRows i) with
    | .rel r v => some (.rel (.inl r) ((Sum.map (fun j => (j,0)) varId) ∘ v))
    | .eq x y => some (.eq (Sum.map (fun j => (j,0)) varId x) (Sum.map (fun j => (j,0)) varId y))⟩

/-- Concrete instructions use the repository's signed exact-one gadget. -/
def program : GadgetProgram (pinSig oneThreeSig Bool) clauseSig where
  dim := 1
  aux := 11
  width := 8
  dom := ⟨Vector.replicate _ none⟩
  eqn := ⟨Vector.ofFn fun i => if i = 0 then some (.eq (.inl (false,0)) (.inl (true,0))) else none⟩
  rel := clauseBlock

private def triples : List (Tuple Bool 3) :=
  [![true,false,false],![false,true,false],![false,false,true]]

private theorem triples_spec (x : Tuple Bool 3) : x ∈ triples ↔ oneInThree x := by
  change x ∈ triples ↔ (x 0).toNat + (x 1).toNat + (x 2).toNat = 1
  have decomp : x = ![x 0,x 1,x 2] := funext (fun i => by fin_cases i <;> rfl)
  conv => lhs; rw [decomp]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

def pins : PinTable oneThreeSig Bool :=
  ⟨finTwoEquiv.symm,(triples.map (fun t => ⟨(),t⟩)).toArray⟩

def tables : RelationTables oneThreeTemplate := ⟨fun _ => triples,fun _ => triples_spec⟩

private def positive : Vector (Atom clauseSig (Fin 1)) 1 :=
  #v[.rel (fun _ => false) (fun _ => 0)]

/-- For (x ∨ x ∨ x), set x, the one pin, selector 0 and both unused slack
bits to true. Decode the numeric variable IDs to assign their witnesses. -/
private def certificate : Vector Bool (program.variableCount 1 1) :=
  Vector.ofFn fun i => match (program.outputNumber pins 1 1).symm i with
    | .inr b => b
    | .inl (.inl (.inl _)) => true
    | .inl (.inl (.inr (.inr _,k))) => k.val == 1 || k.val == 5 || k.val == 9 || k.val == 10
    | _ => false

def smoke : Nat × Nat × Bool × Bool :=
  let rows := program.compile pins positive
  (program.variableCount 1 1,rows.size,(tables.verify certificate rows).1,
    (tables.verify (Vector.replicate _ false) rows).1)

set_option maxRecDepth 8192 in
theorem compile_and_verify_example : smoke = (26,19,true,false) := by decide

theorem repeated_exact_one_unsatisfiable :
    ¬ Solvable oneThreeTemplate (indexedInstance (m := 1) (n := 1) (fun _ => .rel () (fun _ => 0))) := by
  rintro ⟨s,h⟩
  have bad := h (0 : Fin 1)
  change (s 0).toNat + (s 0).toNat + (s 0).toNat = 1 at bad
  cases e : s 0 <;> simp [e] at bad

end ZhukCSP.HardnessExample
