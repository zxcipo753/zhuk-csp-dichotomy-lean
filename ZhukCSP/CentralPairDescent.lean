import ZhukCSP.RelativeObstructionBridges
import Mathlib.Tactic.FinCases

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {B C E U V Q : Subalg X}

/-- A three-pin family with a central first pin is feasible whenever each
single deletion is feasible in the omitted pin's parent. -/
theorem central_three_pins {σ τ δ T K} (b : Strong B (Subalg.full X)) (c : Strong C (Subalg.full X))
    (e : Strong E (Subalg.full X)) (u : StepAt (.localStep .central) σ U B) (v : StepAt T τ V C)
    (q : StepAt K δ Q E) (uv : ∃ x ∈ E.elts, x ∈ U.elts ∧ x ∈ V.elts)
    (uq : ∃ x ∈ C.elts, x ∈ U.elts ∧ x ∈ Q.elts) (vq : ∃ x ∈ B.elts, x ∈ V.elts ∧ x ∈ Q.elts) :
    ∃ x ∈ Q.elts, x ∈ U.elts ∧ x ∈ V.elts := by
  classical
  let parents := ![B,C,E]; let pins := ![U,V,Q]
  let kinds := ![StrongType.localStep .central,T,K]; let tags := ![σ,τ,δ]
  have root (i : Fin 3) : Strong (parents i) (Subalg.full X) := by fin_cases i; exact b; exact c; exact e
  have edges (i : Fin 3) : StepAt (kinds i) (tags i) (pins i) (parents i) := by
    fin_cases i; exact u; exact v; exact q
  have deleted (k : Fin 3) : ∃ x ∈ (parents k).elts, ∀ i, i ≠ k → x ∈ (pins i).elts := by
    fin_cases k
    · obtain ⟨x,h,one,two⟩ := vq
      exact ⟨x,h,by intro i hi; fin_cases i; contradiction; exact one; exact two⟩
    · obtain ⟨x,h,one,two⟩ := uq
      exact ⟨x,h,by intro i hi; fin_cases i; exact one; contradiction; exact two⟩
    · obtain ⟨x,h,one,two⟩ := uv
      exact ⟨x,h,by intro i hi; fin_cases i; exact one; exact two; contradiction⟩
  by_contra miss
  have bad : ¬ ∃ x, ∀ i, x ∈ (pins i).elts := fun ⟨x,h⟩ => miss ⟨x,h 2,h 0,h 1⟩
  rcases relative_obstruction_types (Y := fun _ : Fin 3 => X) (f := fun _ => id) (by decide)
    (fun _ _ _ => rfl) (fun _ => Function.surjective_id) root edges bad deleted with ba | cen | div
  · have badKind : StrongType.localStep .central = .localStep .ba := ba 0
    exact (by decide : LocalType.central ≠ .ba) (StrongType.localStep.inj badKind)
  · exact (by decide : Fintype.card (Fin 3) ≠ 2) cen.1
  · obtain ⟨t,h⟩ := div.1 0; exact StrongType.noConfusion h

/-- An occupied pair of pins, one central, persists along an arbitrary mixed
history whenever both endpoints remain individually attainable with the other
parent. This requires no cycle hypothesis on the reduced parent. -/
theorem central_pair_in_strong_parent {σ τ T} (b : Strong B (Subalg.full X)) (c : Strong C (Subalg.full X))
    (u : StepAt (.localStep .central) σ U B) (v : StepAt T τ V C)
    (hist : Strong Q (Subalg.full X)) (uv : (U.elts ∩ V.elts).Nonempty)
    (uq : ∃ x ∈ C.elts, x ∈ U.elts ∧ x ∈ Q.elts) (vq : ∃ x ∈ B.elts, x ∈ V.elts ∧ x ∈ Q.elts) :
    ∃ x ∈ Q.elts, x ∈ U.elts ∧ x ∈ V.elts := by
  have aux {P Q : Subalg X} (p : Strong P (Subalg.full X)) (h : Strong Q P)
      (hit : ∃ x ∈ P.elts, x ∈ U.elts ∧ x ∈ V.elts)
      (lu : ∃ x ∈ C.elts, x ∈ U.elts ∧ x ∈ Q.elts) (rv : ∃ x ∈ B.elts, x ∈ V.elts ∧ x ∈ Q.elts) :
      ∃ x ∈ Q.elts, x ∈ U.elts ∧ x ∈ V.elts := by
    induction h with
    | refl => exact hit
    | @cons D F P kind edge prev ih =>
      obtain ⟨x,cx,ux,dx⟩ := lu; obtain ⟨y,by',vy,dy⟩ := rv
      obtain ⟨tag,step⟩ := edge
      have last := ih p hit ⟨x,cx,ux,step.1.subset dx⟩ ⟨y,by',vy,step.1.subset dy⟩
      exact central_three_pins b c (prev.trans p) u v step last ⟨x,cx,ux,dx⟩ ⟨y,by',vy,dy⟩
  obtain ⟨x,ux,vx⟩ := uv
  exact aux (.refl _) hist ⟨x,trivial,ux,vx⟩ uq vq

end ZhukCSP.Simplified

