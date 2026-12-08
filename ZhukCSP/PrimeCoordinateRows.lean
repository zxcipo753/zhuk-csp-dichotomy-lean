import ZhukCSP.EmptyRowHyperplane

namespace ZhukCSP.Simplified

variable {V A : Type} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    {I : V → Type} (P : ∀ v, I v → PrimeSumCoordinate (w v))

abbrev ColumnLabels (v : V) := (i : I v) → ZMod (P v i).prime

def readColumns (x : DomainAssignment D) (v : V) (i : I v) := (P v i).label (x v)

def readRowColumns (q : Table V A) (x : q.Local D) (j : Fin q.arity) (i : I (q.scope j)) :=
  (P (q.scope j) i).label (x j)

def restrictColumns (q : Table V A) : ((v : V) → ColumnLabels P v) →+
    ((j : Fin q.arity) → ColumnLabels P (q.scope j)) where
  toFun b j := b (q.scope j)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem row_labels_hom (q : Table V A) : AlgHom (singleAlg (piOp fun i => w (q.scope i)))
    (singleAlg (sumOp (m+2))) (readRowColumns P q) := by
  rintro ⟨⟩ z
  funext j i
  let eval : ((l : Fin q.arity) → ColumnLabels P (q.scope l)) →+ ZMod (P (q.scope j) i).prime :=
    { toFun := fun a => a j i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have maps := map_sum eval (fun k => readRowColumns P q (z k)) Finset.univ
  exact ((P (q.scope j) i).hom () (fun k => z k j)).trans maps.symm

theorem row_labels_idem (q : Table V A) (hw : ∀ v, Idempotent (w v)) :
    Idempotent (sumOp (K := (j : Fin q.arity) → ColumnLabels P (q.scope j)) (m+2)) := by
  intro a; funext j i
  let c := P (q.scope j) i
  obtain ⟨b,hb⟩ := c.onto (a j i)
  have law := (c.hom () (fun _ => b)).symm.trans (congrArg c.label (hw _ b))
  simpa [c,singleAlg,sumOp,Function.comp_def,hb,Finset.sum_apply] using law

theorem row_labels_killed (q : Table V A) (hw : ∀ v, Idempotent (w v))
    (a : (j : Fin q.arity) → ColumnLabels P (q.scope j)) : strategyExponent m • a = 0 := by
  funext j i
  let c := P (q.scope j) i
  obtain ⟨b,hb⟩ := c.onto (a j i)
  have h := congrFun (primeCoordinates_killed (hw (q.scope j)) (primeCoordinates _ b)) c
  change strategyExponent m • c.label b = 0 at h
  change strategyExponent m • a j i = 0
  rwa [hb] at h

/-- The empty-row alternative of 44 specialized to actual product reads
on a network. Each chosen coordinate is an onto prime-sum quotient map
on the corresponding original domain. The characteristic and squarefree
annihilator are derived, and the parameter map may have a kernel. -/
theorem prime_coordinate_empty_row [Fintype A] [∀ v, Fintype (I v)] [AddCommGroup G]
    {net : J → Table V A} (hw : ∀ v, Idempotent (w v)) (r : J) (cl : (net r).CompatibleOn D w)
    (φ : G →+ ((v : V) → ColumnLabels P v)) (g₀ : G)
    (blocked : restrictColumns P (net r) (φ g₀) ∉ readRowColumns P (net r) '' (net r).typedRows D)
    (weak : ∀ g, ∃ x : DomainAssignment D, readColumns P x = φ g ∧ (∀ j, j ≠ r → (net j).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readColumns P x = φ g}
    U = ∅ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ U = {g | f g = c} := by
  classical
  let _ (v : V) (i : I v) : NeZero (P v i).prime := ⟨(P v i).primality.ne_zero⟩
  exact empty_row_hyperplane r cl (readColumns P) φ (readRowColumns P (net r)) (restrictColumns P (net r))
    (fun _ => rfl) (row_labels_hom P _) (row_labels_idem P _ hw)
    (strategyExponent_squarefree m) (row_labels_killed P _ hw) g₀ blocked weak

end ZhukCSP.Simplified
