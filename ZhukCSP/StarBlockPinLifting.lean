import ZhukCSP.LinearStarSubalgebras
import ZhukCSP.StrongMeetTheorem

namespace ZhukCSP.Simplified

variable {X Q : StrategyCarrier m} [Nonempty X] {P B U : Subalg X} {f : X → Q}

/-- Once a split occurrence lies in a single linear star block, any occupied
local restriction of its strong witness parent preserves every projected class.
The simultaneous absorber in an S-step survives the relative trace by 78(s). -/
theorem local_pin_star_image (hom : X.Hom Q f) (lin : LinearEquality Q)
    (pr : Strong P (Subalg.full X)) (br : Strong B (Subalg.full X)) (inc : P.elts ⊆ B.elts)
    {k σ} (pin : StepAt (.localStep k) σ U B) (hit : (P.elts ∩ U.elts).Nonempty)
    (bound : ∀ x ∈ P.elts, ∀ y ∈ P.elts, congruenceStar (equalityCongruence (algebra Q)) (f x) (f y)) :
    (P.meet U hit).image hom = P.image hom := by
  have eqn (h) : P.meet B h = P := Subalg.ext (Set.inter_eq_left.mpr inc)
  have st := strong_meet_step pr br pin hit
  simp only [eqn] at st
  rcases st with same | s
  · exact congrArg (fun H : Subalg X => H.image hom) same
  have free : BACFree (P.image hom).alg := by
    apply linear_star_subalgebra_free lin
    rintro _ ⟨x,px,rfl⟩ _ ⟨y,py,rfl⟩
    exact bound x px y py
  exact (local_step_image hom ⟨σ,s⟩).resolve_right (no_local_step_of_free free)

/-- Several pinned occurrences may have different local types and different
witnessing terms. At a fixed linear star block every upper quotient label
can be restored simultaneously on all the pins. -/
theorem finite_local_star_lifting {I : Type} [Fintype I] (hom : X.Hom Q f) (lin : LinearEquality Q)
    (pr : Strong P (Subalg.full X)) {B U : I → Subalg X} (br : ∀ i, Strong (B i) (Subalg.full X))
    (inc : ∀ i, P.elts ⊆ (B i).elts) {k : I → LocalType} {σ : I → Congruence (algebra X)}
    (pins : ∀ i, StepAt (.localStep (k i)) (σ i) (U i) (B i))
    (hit : ∃ x ∈ P.elts, ∀ i, x ∈ (U i).elts)
    (bound : ∀ x ∈ P.elts, ∀ y ∈ P.elts, congruenceStar (equalityCongruence (algebra Q)) (f x) (f y))
    {a} (pa : a ∈ P.elts) : ∃ x ∈ P.elts, (∀ i, x ∈ (U i).elts) ∧ f x = f a := by
  classical
  obtain ⟨w,pw,uw⟩ := hit
  let V (s : Finset I) : Subalg X := {
    elts := {x ∈ P.elts | ∀ i ∈ s, x ∈ (U i).elts}
    live := ⟨w,pw,fun i _ => uw i⟩
    closed := fun t x h => ⟨P.closed t _ (fun j => (h j).1),fun i hi => (U i).closed t _ (fun j => (h j).2 i hi)⟩ }
  have each (s : Finset I) : Strong (V s) (Subalg.full X) ∧ (V s).image hom = P.image hom := by
    induction s using Finset.induction_on with
    | empty =>
      have e : V ∅ = P := Subalg.ext (by ext x; simp [V])
      exact e.symm ▸ ⟨pr,rfl⟩
    | insert i s _ ih =>
      have hi : ((V s).elts ∩ (U i).elts).Nonempty := ⟨w,⟨pw,fun j _ => uw j⟩,uw i⟩
      have e : (V s).meet (U i) hi = V (insert i s) := by
        apply Subalg.ext; ext x; change ((_ ∧ _) ∧ _) ↔ _ ∧ ∀ j ∈ insert i s, _
        rw [Finset.forall_mem_insert]; tauto
      rw [← e]
      exact ⟨strong_meet_root ih.1 (.cons ⟨_,pins i⟩ (br i)) hi,
        (local_pin_star_image hom lin ih.1 (br i) (fun _ h => inc i h.1) (pins i) hi
          (fun x hx y hy => bound x hx.1 y hy.1)).trans ih.2⟩
  have mem : f a ∈ (P.image hom).elts := ⟨a,pa,rfl⟩
  obtain ⟨x,hx,eqn⟩ := (each Finset.univ).2.symm ▸ mem
  exact ⟨x,hx.1,fun i => hx.2 i (Finset.mem_univ _),eqn⟩

end ZhukCSP.Simplified

