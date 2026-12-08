import ZhukCSP.StrongAnchorClasses

namespace ZhukCSP.Simplified

theorem Strong.first_pin {X : StrategyCarrier m} {B P : Subalg X} (path : Strong B P) (diff : B ≠ P) :
    ∃ G T σ, StepAt T σ G P ∧ Strong B G := by
  induction path with
  | refl => exact (diff rfl).elim
  | @cons B E P K edge earlier ih =>
    by_cases same : E=P
    · subst E; obtain ⟨σ,st⟩ := edge; exact ⟨B,K,σ,st,.refl _⟩
    · obtain ⟨G,T,σ,st,tail⟩ := ih same; exact ⟨G,T,σ,st,.cons edge tail⟩

/-- Choose a feasible box above the prescribed parent at which changing
one coordinate loses feasibility. The returned pin is still an ambient
congruence of that coordinate. -/
theorem first_lost_coordinate {I : Type} [Finite I] [DecidableEq I] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] (B : ∀ i, Subalg (Y i)) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (ok : (∀ i, Subalg (Y i)) → Prop) (top : ok (fun i => Subalg.full (Y i))) (bad : ¬ ok B) :
    ∃ (P : ∀ i, Subalg (Y i)) (y : I) (G : Subalg (Y y)) (T : StrongType) (σ : Congruence (algebra (Y y))),
      (∀ i, Strong (P i) (Subalg.full (Y i))) ∧ (∀ i, Strong (B i) (P i)) ∧
      StepAt T σ G (P y) ∧ Strong (B y) G ∧ ok P ∧ ¬ ok (Function.update P y G) := by
  classical
  let pool (P : ∀ i, Subalg (Y i)) : Set ((i : I) × Y i) := {z | z.2 ∈ (P z.1).elts}
  let admissible (U : Set ((i : I) × Y i)) := ∃ P, pool P = U ∧ ok P ∧
    (∀ i, Strong (P i) (Subalg.full (Y i))) ∧ ∀ i, Strong (B i) (P i)
  obtain ⟨_,_,best⟩ := exists_minimal_subset (P := admissible) (U := pool (fun i => Subalg.full (Y i)))
    ⟨_,rfl,top,fun _ => .refl _,base⟩
  obtain ⟨P,rfl,op,root,paths⟩ := best.1
  obtain ⟨y,ne⟩ : ∃ y, B y ≠ P y := by
    by_contra! same; exact bad ((funext same).symm ▸ op)
  obtain ⟨G,T,σ,st,tail⟩ := (paths y).first_pin ne
  refine ⟨P,y,G,T,σ,root,paths,st,tail,op,?_⟩
  let Z := Function.update P y G
  have sub (i) : (Z i).elts ⊆ (P i).elts := by
    by_cases e : i=y
    · subst i; simpa [Z] using st.1.subset
    · simp [Z,Function.update_of_ne e]
  intro oz
  have hZ : admissible (pool Z) := by
    refine ⟨Z,rfl,oz,fun i => ?_,fun i => ?_⟩ <;> by_cases e : i=y
    · subst i; simpa [Z] using (Strong.cons (T := T) ⟨σ,st⟩ (root y))
    · simpa [Z,Function.update_of_ne e] using root i
    · subst i; simpa [Z] using tail
    · simpa [Z,Function.update_of_ne e] using paths i
  obtain ⟨_,x,px,out⟩ := Set.ssubset_iff_exists.mp st.1
  have back : pool P ⊆ pool Z := best.2 hZ (fun a h => sub a.1 h)
  have small := back (a := ⟨y,x⟩) px
  exact out (by simpa [pool,Z] using small)

end ZhukCSP.Simplified
