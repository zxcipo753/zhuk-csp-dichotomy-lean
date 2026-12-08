import ZhukCSP.Consistency

namespace ZhukCSP

/-- The first constraint pins the left variable. The second transmits the pin one round later. -/
def pinAndEquality : Bool → Table Bool Bool
  | false => ⟨1,fun _ => false,{![true]}⟩
  | true => ⟨2,![false,true],{![false,false],![true,true]}⟩

theorem pin_propagation : (true,false) ∈ pruneStep pinAndEquality Finset.univ ∧
    pruneStep pinAndEquality (pruneStep pinAndEquality Finset.univ) = {(false,true),(true,true)} := by
  decide

/-- Three disequality edges on a triangle give a nonempty arc-consistent no-instance. -/
def triangle (i : Fin 3) : Table (Fin 3) Bool :=
  ⟨2,![i,i+1],{![false,true],![true,false]}⟩

theorem triangle_one_consistent : OneConsistent triangle Finset.univ := by
  unfold OneConsistent
  decide

theorem triangle_unsat : ¬ ∃ s, NetworkSolution triangle Finset.univ s := by
  unfold NetworkSolution InDomain Table.Satisfied
  decide

/-- Equal positions in a scope refer to a single value, even during pruning. -/
def repeatedDisequality (_ : Unit) : Table Unit Bool := ⟨2,fun _ => (),{![false,true],![true,false]}⟩

theorem repeated_scope_wipeout : pruneStep repeatedDisequality Finset.univ = ∅ := by decide

end ZhukCSP
