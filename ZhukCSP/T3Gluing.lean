import ZhukCSP.T3Assignments
import ZhukCSP.MinimalProjections

namespace ZhukCSP

def BoundaryVariable (net : J → Table V A) (Ω : Set J) (v : V) :=
  (∃ r ∈ Ω, (net r).mentions v) ∧ ∃ r ∉ Ω, (net r).mentions v

/-- Glue assignments across a cut in the constraint set. Interior variables
can be replaced even when they have no distinguished copies. -/
theorem glue_constraint_cut {net : J → Table V A} {E : Domains V A} (Ω : Set J)
    {s t : V → A} (hs : NetworkSolution (fun r : Ω => net r.val) E s) (ht : InDomain t E)
    (out : ∀ r ∉ Ω, (net r).Satisfied t) (agree : ∀ v, BoundaryVariable net Ω v → s v = t v) :
    ∃ z, NetworkSolution net E z := by
  classical
  let z (v : V) := if ∃ r ∈ Ω, (net r).mentions v then s v else t v
  refine ⟨z,⟨fun v => by dsimp [z]; split <;> first | apply hs.1 | apply ht,fun r => ?_⟩⟩
  by_cases h : r ∈ Ω
  · have e : z ∘ (net r).scope = s ∘ (net r).scope := by
      funext i; exact ite_eq_left ⟨r,h,i,rfl⟩
    change z ∘ (net r).scope ∈ _
    rw [e]; exact hs.2 ⟨r,h⟩
  · have e : z ∘ (net r).scope = t ∘ (net r).scope := by
      funext i; change (if _ then _ else _) = _
      split
      · next h' => exact agree _ ⟨h',r,h,i,rfl⟩
      · rfl
    change z ∘ (net r).scope ∈ _
    rw [e]; exact out r h

/-- A proper cut of a crucial network with a subdirect reduced component
cannot have a single separator. Weakening one interior row already supplies
the outside assignment needed for the gluing argument. -/
theorem crucial_multiple_boundary {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (crucial : CrucialIn net D E w) {Ω : Set J}
    (someRow : Ω.Nonempty) (sd : SolutionsSubdirect (fun r : Ω => net r.val) E)
    (u : V) : ∃ v, BoundaryVariable net Ω v ∧ v ≠ u := by
  classical
  by_contra! only
  obtain ⟨k,hk⟩ := someRow
  obtain ⟨x,hx,other,_,_⟩ := crucial.2 k
  obtain ⟨s,hs,e⟩ := sd u (x u).val (hx u)
  apply crucial.1
  exact glue_constraint_cut Ω hs hx (fun r hr => other r (fun eqn => hr (eqn.symm ▸ hk)))
    (fun v hv => by obtain rfl := only v hv; exact e)

variable [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))

theorem t3_single_boundary (le : E ⊆ D) (bad : ¬ ∃ s, NetworkSolution net E s) {u : V}
    (sep : ∀ v, BoundaryVariable net Ω v → v = u) (sd : SolutionsSubdirect (fun r : Ω => net r.val) E) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s := by
  rintro ⟨s,hs⟩
  let t := (sideValues hs.1 le true).values
  have ht : InDomain t E := sideValues_mem hs.1 le true
  obtain ⟨y,hy,e⟩ := sd u (t u) (ht u)
  exact bad (glue_constraint_cut Ω hy ht (fun r hr => t3_outside H Ω irr hs le hr)
    (fun v hv => by simpa only [sep v hv] using e))

/-- The single-separator case of 9.13 for a minimal central reduction.
Only original subdirectness and one reduced component solution are needed. -/
theorem t3_single_boundary_central (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (le : E ⊆ D) (crucial : CrucialIn net D E w) {u}
    (sep : ∀ v, BoundaryVariable net Ω v → v=u)
    (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ IsCentral (w v) B) (domainFiber D E v))
    (sd : SolutionsSubdirect (fun r : Ω => net r.val) D)
    (sat : ∃ s, NetworkSolution (fun r : Ω => net r.val) E s) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s :=
  t3_single_boundary H Ω irr le crucial.1 sep
    (minimal_center_solutions_subdirect (fun r => cl r.val) hw sd le minimal sat)

theorem t3_single_boundary_pc (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v)))
    (le : E ⊆ D) (crucial : CrucialIn net D E w) {u}
    (sep : ∀ v, BoundaryVariable net Ω v → v=u)
    (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D E v))
    (sd : SolutionsSubdirect (fun r : Ω => net r.val) D)
    (sat : ∃ s, NetworkSolution (fun r : Ω => net r.val) E s) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s :=
  t3_single_boundary H Ω irr le crucial.1 sep
    (minimal_pc_solutions_subdirect (fun r => cl r.val) hw cf bf sd le minimal sat)

end ZhukCSP
