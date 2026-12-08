import ZhukCSP.BooleanGadgets

namespace ZhukCSP
namespace Interpretation
variable {T : Template S A} {E : Template U B} (K : Interpretation T E)

private def freeAddress [Fintype V] (P : PP U V) :
    (((V ⊕ P.Aux) × Fin K.dim) ⊕ (j : (V ⊕ P.Aux) ⊕ P.body.Row) × (K.blocks P.body j).Aux) →
      (V × Fin K.dim) ⊕ ((P.Aux × Fin K.dim) ⊕
        (j : (V ⊕ P.Aux) ⊕ P.body.Row) × (K.blocks P.body j).Aux)
  | .inl (.inl v,i) => .inl (v,i)
  | .inl (.inr u,i) => .inr (.inl (u,i))
  | .inr z => .inr (.inr z)

/-- Compile a pp formula while keeping the coordinates of its free variables
as ports. Old witnesses receive code blocks, and each atom has private witnesses. -/
def liftPP [Fintype V] (P : PP U V) : PP S (V × Fin K.dim) :=
  { Aux := (P.Aux × Fin K.dim) ⊕ (j : (V ⊕ P.Aux) ⊕ P.body.Row) × (K.blocks P.body j).Aux
    body := { Row := (flatten (K.blocks P.body)).Row
              atom := fun i => ((flatten (K.blocks P.body)).atom i).map (K.freeAddress P) } }

theorem liftPP_spec [Fintype V] (P : PP U V) (x : V → {a // K.domain.Holds T a}) :
    (K.liftPP P).Holds T (fun z => (x z.1).val z.2) ↔ P.Holds E (K.decode ∘ x) := by
  constructor
  · rintro ⟨w,hw⟩
    let v : (V ⊕ P.Aux) × Fin K.dim → A
      | (.inl i,j) => (x i).val j
      | (.inr u,j) => w (.inl (u,j))
    have blocks (j) : (K.blocks P.body j).Holds T v := by
      refine ⟨fun u => w (.inr ⟨j,u⟩),fun i => ?_⟩
      have hi := (Atom.eval_map ..).mp ((Atom.eval_map ..).mp (hw ⟨j,i⟩))
      convert hi using 2
      funext z; rcases z with ⟨(i | u),k⟩ | u <;> rfl
    have hd i := (K.domain.holds_rename _ _ _).mp (blocks (.inl i))
    refine ⟨fun u => K.decode ⟨_,hd (.inr u)⟩,fun i => ?_⟩
    have hi := (K.atomBlock_correct (P.body.atom i) v hd).1 (blocks (.inr i))
    convert hi using 2
    rename_i z; cases z <;> rfl
  · rintro ⟨w,hw⟩
    choose u hu using fun j => K.onto (w j)
    let y := Sum.elim x u
    let v (z : (V ⊕ P.Aux) × Fin K.dim) := (y z.1).val z.2
    have hd i : K.domain.Holds T (fun j => v (i,j)) := (y i).property
    have h (j) : (K.blocks P.body j).Holds T v := by
      cases j with
      | inl i => exact (K.domain.holds_rename ..).2 (hd i)
      | inr i =>
        apply (K.atomBlock_correct (P.body.atom i) v hd).2
        convert hw i using 2
        rename_i z; cases z with
        | inl => rfl
        | inr a => exact hu a
    choose a ha using h
    refine ⟨Sum.elim (fun z => (u z.1).val z.2) (fun ⟨j,b⟩ => a j b),fun ⟨j,i⟩ =>
      (Atom.eval_map ..).2 ((Atom.eval_map ..).2 ?_)⟩
    convert ha j i using 2
    funext z; rcases z with ⟨(k | l),d⟩ | b <;> rfl

/-- Compose any interpretation of positive exact-one with the signed clause gadgets. -/
def signedClauses {T : Template S A} (K : Interpretation T oneThreeTemplate) :
    Interpretation T clauseTemplate where
  dim := K.dim
  positive := K.positive
  domain := K.domain
  decode := K.decode
  onto := K.onto
  equality := K.equality
  eq_spec := K.eq_spec
  graph r := K.liftPP (clauseGadget r)
  graph_spec r x := (K.liftPP_spec (clauseGadget r) x).trans (clauseGadget_correct r _)

end Interpretation
end ZhukCSP
