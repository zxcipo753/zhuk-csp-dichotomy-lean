import ZhukCSP.HardnessInterpretation
import ZhukCSP.HardnessComposition
import ZhukCSP.HardnessEmission

namespace ZhukCSP

/-- Upper bounds from the evaluation table for a relation with at most k ports
over a q-element carrier. There are at most q^k rows in the input relation. -/
def tableAuxBound (q k : Nat) := q ^ (q ^ k)
def tableRowBound (S : Signature) (q k : Nat) :=
  k + ∑ s : S.Sym, (tableAuxBound q k) ^ S.ar s

private theorem repack [Fintype A] [Nonempty A] [Fintype V] (T : Template S A)
    (P : PP S V) (ne : ∃ x, P.Holds T x) (size : Fintype.card V ≤ k) :
    ∃ d : BlockTable S V (tableAuxBound (Fintype.card A) k) (tableRowBound S (Fintype.card A) k),
      ∀ x, d.Holds T x ↔ P.Holds T x := by
  classical
  have inv : Invariant T (P.Holds T) := by
    intro n _ f hf x hx; exact hf.pp P x hx
  obtain ⟨Q,hQ,aux,rows⟩ := finite_pol_inv_bounded T ne inv
  have tuples : Nat.card {x // P.Holds T x} ≤ Fintype.card A ^ k := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans ((by simp : Fintype.card (V → A) =
      Fintype.card A ^ Fintype.card V).le.trans (Nat.pow_le_pow_right Fintype.card_pos size))
  have ha := Nat.pow_le_pow_right (n := Fintype.card A) Fintype.card_pos tuples
  have hr : Fintype.card Q.body.Row ≤ tableRowBound S (Fintype.card A) k := rows.trans
    (Nat.add_le_add size (Finset.sum_le_sum (fun s _ => Nat.pow_le_pow_left ha (S.ar s))))
  exact ⟨packBlock Q (aux.le.trans ha) hr,fun x =>
    (packBlock_spec Q _ hr T x).trans (hQ x).symm⟩

/-- Recompile the three kinds of formulas against a single explicit size
limit. The eight clause formulas may first be obtained by gadget composition. -/
theorem bounded_clause_program [Fintype A] [Nonempty A] {T : Template S A}
    (K : Interpretation T clauseTemplate) :
    ∃ G : GadgetProgram S clauseSig, G.Defines T clauseTemplate ∧ G.dim = K.dim ∧
      G.aux = tableAuxBound (Fintype.card A) (3*K.dim) ∧
      G.width = tableRowBound S (Fintype.card A) (3*K.dim) := by
  classical
  obtain ⟨b,_⟩ := K.onto false
  obtain ⟨d,hd⟩ := repack T K.domain ⟨b.val,b.property⟩ (k := 3*K.dim) (by simp; omega)
  obtain ⟨e,he⟩ := repack T K.equality ⟨_,(K.eq_spec b b).2 rfl⟩ (k := 3*K.dim)
    (by simp [Fintype.card_prod]; omega)
  have inhabitedGraph (r : clauseSig.Sym) : ∃ x, (K.graph r).Holds T x := by
    choose v hv using fun i => K.onto (!(r i))
    refine ⟨_,(K.graph_spec r v).2 ?_⟩
    exact (funext hv) ▸ (threeSATClause_nontrivial r).2
  choose g hg using fun s => repack T (K.graph s) (inhabitedGraph s) (k := 3*K.dim)
    (by change Fintype.card (Fin 3 × Fin K.dim) ≤ _; rw [Fintype.card_prod]; simp)
  exact ⟨_,GadgetProgram.defines_of_formulas K d e g hd he hg,rfl,rfl,rfl⟩

end ZhukCSP
