import ZhukCSP.RelativeFourObstructions
import ZhukCSP.DividingPinCorners

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} [Nonempty X] {P B D U V : Subalg X}

/-- Restore a pair of PC pins in an independent strong parent. If their
two occupied traces were disjoint, their ambient kernels would coincide.
An original pair witness then puts either individual lift in both pins. -/
theorem pc_pair_inside_parent (p : Strong P (Subalg.full X)) (b : Strong B (Subalg.full X))
    (d : Strong D (Subalg.full X)) (pb : P.elts ⊆ B.elts) (pd : P.elts ⊆ D.elts)
    {σ τ} (u : StepAt (.factor .pc) σ U B) (v : StepAt (.factor .pc) τ V D)
    (one : (P.elts ∩ U.elts).Nonempty) (two : (P.elts ∩ V.elts).Nonempty)
    (pair : (U.elts ∩ V.elts).Nonempty) : ∃ x ∈ P.elts, x ∈ U.elts ∧ x ∈ V.elts := by
  classical
  by_contra miss
  obtain ⟨x,px,ux⟩ := one; obtain ⟨y,py,vy⟩ := two
  have aa := strict_pin_trace p b pb u ⟨x,px,ux⟩ ⟨y,py,fun h => miss ⟨y,py,h,vy⟩⟩
  have bb := strict_pin_trace p d pd v ⟨y,py,vy⟩ ⟨x,px,fun h => miss ⟨x,px,ux,h⟩⟩
  let F := factorOfCongruence X σ
  have eqn : F.kernel = σ := congruence_ext_rel (factor_kernel_iff σ)
  have fu : StepAt (.factor .pc) F.kernel U B := eqn.symm ▸ u
  have rig := F.rigid_of_nonlinear (dividing_tag_star fu).1 (F.step_matches fu).2
  have same := rigid_disjoint_factors p aa bb (fun ⟨z,l,r⟩ => miss ⟨z,l.1,l.2,r.2⟩) (eqn ▸ rig)
  obtain ⟨z,uz,vz⟩ := pair
  exact miss ⟨x,px,ux,factor_pin_stable v (pd px) vz ((same x z).mp (same_dividing_pin u ux uz))⟩

/-- Pairwise witnesses can lie outside the common parent. Individual
witnesses lie inside it. Intersecting one pin with the current parent
preserves all other individual witnesses by the preceding pair theorem. -/
theorem pc_family_inside_parent {I : Type} [Fintype I] {B U : I → Subalg X} {σ : I → Congruence (algebra X)}
    (base : ∀ i, Strong (B i) (Subalg.full X)) (steps : ∀ i, StepAt (.factor .pc) (σ i) (U i) (B i))
    (root : Strong P (Subalg.full X)) (sub : ∀ i, P.elts ⊆ (B i).elts)
    (single : ∀ i, (P.elts ∩ (U i).elts).Nonempty)
    (pair : ∀ i j, ((U i).elts ∩ (U j).elts).Nonempty) : ∃ x ∈ P.elts, ∀ i, x ∈ (U i).elts := by
  classical
  have aux (s : Finset I) {Q : Subalg X} (q : Strong Q (Subalg.full X)) (le : Q.elts ⊆ P.elts)
      (live : ∀ i ∈ s, (Q.elts ∩ (U i).elts).Nonempty) : ∃ x ∈ Q.elts, ∀ i ∈ s, x ∈ (U i).elts := by
    induction s using Finset.induction_on generalizing Q with
    | empty => obtain ⟨x,hx⟩ := Q.live; exact ⟨x,hx,by simp⟩
    | insert i s hi ih =>
      have qi := live i (Finset.mem_insert_self _ _)
      let W := Q.meet (U i) qi
      have wr : Strong W (Subalg.full X) := strong_meet_root q (.cons ⟨σ i,steps i⟩ (base i)) qi
      have next (j) (hj : j ∈ s) : (W.elts ∩ (U j).elts).Nonempty := by
        obtain ⟨x,hx,ui,uj⟩ := pc_pair_inside_parent q (base i) (base j) (le.trans (sub i))
          (le.trans (sub j)) (steps i) (steps j) qi (live j (Finset.mem_insert_of_mem hj)) (pair i j)
        exact ⟨x,⟨hx,ui⟩,uj⟩
      obtain ⟨x,hx,each⟩ := ih wr (fun _ h => le h.1) next
      exact ⟨x,hx.1,fun j hj => (Finset.mem_insert.mp hj).elim (fun e => e ▸ hx.2) (each j)⟩
  simpa only [Finset.mem_univ,forall_const] using aux Finset.univ root Set.Subset.rfl (fun i _ => single i)

end ZhukCSP.Simplified

