import ZhukCSP.NetworkLifting
import ZhukCSP.EquationRecovery

namespace ZhukCSP.LabelledRelaxation

/-- The parameter map in 5.7 can identify different parameters. Keep the
parameter as part of the witness and impose equality in the quotient. -/
theorem fibre_parameters [AddCommGroup G] {u : Op X (m+2)} {O : Set X} [Fact p.Prime]
    (L : LabelledRelaxation u O p) (hz : Idempotent (sumOp (K := ZMod p) (m+2)))
    (hg : Idempotent (sumOp (K := G) (m+2))) {q : Op Q (m+2)} (read : X → Q) (φ : G → Q)
    (hr : AlgHom (singleAlg u) (singleAlg q) read)
    (hφ : AlgHom (singleAlg (sumOp (m+2))) (singleAlg q) φ)
    (covers : ∀ g, ∃ x z, L.rel x z ∧ read x = φ g) :
    let B := {g | ∃ x ∈ O, read x = φ g}
    B = ∅ ∨ B = Set.univ ∨ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ B = {g | f g = c} := by
  let W := {z : G × L.Carrier // read z.2.val.1 = φ z.1}
  let M : Alg (oneOpSig (m+2)) W := ⟨fun s x => by
    let gs := fun j => (x j).val.1
    let ys := fun j => (x j).val.2
    refine ⟨(sumOp (m+2) gs,L.algebra.op s ys),?_⟩
    exact (hr s _).trans ((congrArg q (funext (fun j => (x j).property))).trans (hφ s gs).symm)⟩
  let B := {g | ∃ x ∈ O, read x = φ g}
  have matchZero (g : G) : (∃ z : W, z.val.1 = g ∧ z.val.2.val.2 = 0) ↔ g ∈ B := by
    constructor
    · rintro ⟨z,rfl,e⟩; exact ⟨_,(L.zero _).mp (e ▸ z.val.2.property),z.property⟩
    · rintro ⟨x,h,e⟩; exact ⟨⟨(g,⟨(x,0),(L.zero x).mpr h⟩),e⟩,rfl,rfl⟩
  rcases affine_parameter_lifting p m hg hz (M := M) (param := fun z => z.val.1)
      (label := fun z => z.val.2.val.2) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun g => by obtain ⟨x,z,h,e⟩ := covers g; exact ⟨⟨(g,⟨(x,z),h⟩),e⟩,rfl⟩) with no | all | ⟨f,c,onto,h⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun g hg => no g ((matchZero g).mpr hg)))
  · exact Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr (fun g => (matchZero g).mp (all g))))
  · exact Or.inr (Or.inr ⟨f,c,onto,Set.ext (fun g => (matchZero g).symm.trans (h g))⟩)

end ZhukCSP.LabelledRelaxation
