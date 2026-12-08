import ZhukCSP.MinimalStrongDescent

namespace ZhukCSP

/-- The common-binary-term case of 8.5 for a prescribed minimal
reduction. The image of the restricted solution relation at a coordinate
is itself an absorbing block for precisely the prescribed term. -/
theorem minimal_binary_solutions_subdirect {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w)
    (sd : SolutionsSubdirect net D) (le : E ⊆ D) {t : Term (oneOpSig m) (Fin 2)}
    (minimal : ∀ v, Minimal (fun U => BinaryBlock (singleAlg (w v)) t U Set.univ) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  obtain ⟨s,hs⟩ := sat
  let x : tableSolutions net D := ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2⟩
  let f (v : V) (x : tableSolutions net D) := x.val v
  have hom (v) : AlgHom (singleAlg (subOp (tableSolutions_closed cl))) (singleAlg (w v)) (f v) :=
    fun _ _ => rfl
  let U := {z : tableSolutions net D | ∀ v, f v z ∈ domainFiber D E v}
  have block : BinaryBlock (singleAlg (subOp (tableSolutions_closed cl))) t U Set.univ :=
    binary_term_box hom (fun v => (minimal v).1) ⟨x,hs.1⟩
  intro v a ha
  have sub : f v '' U ⊆ domainFiber D E v := fun _ ⟨_,hz,e⟩ => e ▸ hz v
  have back := (minimal v).2 (binary_term_image (hom v) (solution_eval_onto sd v) block) sub
  obtain ⟨z,hz,eqn⟩ := back (a := ⟨a,le ha⟩) ha
  exact ⟨DomainAssignment.values z.val,⟨hz,z.property⟩,congrArg Subtype.val eqn⟩

/-- The three minimal nonlinear reductions from §6.5. Binary minimality
is relative to the common binary term. A PC step requires eligible domains. -/
def MinimalNonlinearReduction [Finite A] {D : Domains V A} (w : ∀ v, Op (DomainAt D v) m) (E : Domains V A) :=
  MinimalStrongStep w E ∨ PCStage w ∧ ∀ v, Minimal
    (fun B => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D E v)

theorem minimal_nonlinear_solutions_subdirect [Fintype V] [Fintype A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (sd : SolutionsSubdirect net D) (le : E ⊆ D) (minimal : MinimalNonlinearReduction w E)
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  classical
  rcases minimal with strong | ⟨elig,pc⟩
  · cases strong with
    | binary t h => exact minimal_binary_solutions_subdirect cl sd le h sat
    | central h => exact minimal_center_solutions_subdirect cl hw sd le h sat
  · exact minimal_pc_solutions_subdirect cl hw elig.2 elig.1 sd le pc sat

end ZhukCSP
