import ZhukCSP.LinearBoxProjection
import ZhukCSP.MinimalNonlinearProjection

namespace ZhukCSP

/-- The minimal inhabited linear subuniverses are exactly the prime-kernel
classes. In particular the class through an assignment is canonical. -/
theorem minimal_linear_iff_class {w : Op A m} (hi : Idempotent w) {U : Set A} (a : A) (ha : a ∈ U) :
    Minimal (fun B : Set A => B.Nonempty ∧ LinearStrategyBlock w B) U ↔
      U = {b | (primeKernel w).r b a} := by
  let θ := primeKernel w
  have lin : LinearStrategyBlock w {b | θ.r b a} := by
    refine ⟨fun s x h => ?_,fun _ _ e h => θ.trans (θ.symm e) h⟩
    exact (hi a) ▸ θ.compat s x (fun _ => a) h
  constructor
  · intro h
    have sub : {b | θ.r b a} ⊆ U := fun b hb => h.1.2.2 a b (θ.symm hb) ha
    exact Set.Subset.antisymm (h.2 ⟨⟨a,θ.refl a⟩,lin⟩ sub) sub
  · rintro rfl
    refine ⟨⟨⟨a,θ.refl a⟩,lin⟩,?_⟩
    rintro B ⟨⟨b,hb⟩,sub⟩ le x hx
    exact sub.2 b x (θ.trans (le hb) (θ.symm hx)) hb

/-- The linear case of 8.5 on a full network solution relation. A
nonempty intersection with the minimal reduction remains subdirect. -/
theorem minimal_linear_solutions_subdirect [Fintype V] [Fintype A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, Idempotent (w v))
    (bf : ∀ v, BinaryFree (singleAlg (w v))) (sd : SolutionsSubdirect net D) (le : E ⊆ D)
    (minimal : ∀ v, Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (w v) U) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  classical
  apply subdirect_of_minimal_projections le minimal sat
  dsimp only
  intro v
  let op := subOp (tableSolutions_closed cl)
  let f (j : V) (x : tableSolutions net D) := x.val j
  have hom (j) : AlgHom (singleAlg op) (singleAlg (w j)) (f j) := fun _ _ => rfl
  obtain ⟨s,hs⟩ := sat
  let x : tableSolutions net D := ⟨fun j => ⟨s j,le (hs.1 j)⟩,hs.2⟩
  exact linear_box_projection hw (fun j => (minimal j).1.2) hom (bf v) (hom v) (solution_eval_onto sd v) ⟨x,hs.1⟩

/-- All four cases of 8.5, including the prime-kernel linear case. -/
theorem zhuk_8_5 [Fintype V] [Fintype A] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (sd : SolutionsSubdirect net D) (le : E ⊆ D)
    (red : MinimalNonlinearReduction w E ∨ (∀ v, BinaryFree (singleAlg (w v))) ∧
      ∀ v, Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (w v) U) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  classical
  rcases red with nonlinear | ⟨bf,minimal⟩
  · exact minimal_nonlinear_solutions_subdirect cl hw sd le nonlinear sat
  · exact minimal_linear_solutions_subdirect cl (fun v => (hw v).1.2.1) bf sd le minimal sat

end ZhukCSP
