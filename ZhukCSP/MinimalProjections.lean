import ZhukCSP.MinimalStrategies

namespace ZhukCSP

theorem tableSolutions_closed {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) : IsSubuniverse (singleAlg (piOp w)) (tableSolutions net D) :=
  fun _ x h r => cl r (fun k j => x k ((net r).scope j)) (fun k => h k r)

theorem solution_eval_onto {net : J → Table V A} {D : Domains V A} (sd : SolutionsSubdirect net D)
    (v : V) : Function.Surjective (fun x : tableSolutions net D => x.val v) := by
  intro a
  obtain ⟨s,hs,e⟩ := sd v a.val a.property
  exact ⟨⟨fun j => ⟨s j,hs.1 j⟩,hs.2⟩,Subtype.ext e⟩

/-- For a nonempty restricted solution set, it suffices to identify the
algebraic type of each projection. Fiberwise minimality forces surjectivity. -/
theorem subdirect_of_minimal_projections {net : J → Table V A} {D E : Domains V A}
    {P : ∀ v, Set (DomainAt D v) → Prop} (le : E ⊆ D)
    (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ P v B) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s)
    (proj : let U := {x : tableSolutions net D | ∀ v, x.val v ∈ domainFiber D E v}
      ∀ v, P v ((fun x : tableSolutions net D => x.val v) '' U)) : SolutionsSubdirect net E := by
  let U := {x : tableSolutions net D | ∀ v, x.val v ∈ domainFiber D E v}
  obtain ⟨s,hs⟩ := sat
  let x : tableSolutions net D := ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2⟩
  have hit : U.Nonempty := ⟨x,hs.1⟩
  intro v a ha
  let f (x : tableSolutions net D) := x.val v
  have sub : f '' U ⊆ domainFiber D E v := by rintro _ ⟨z,hz,rfl⟩; exact hz v
  have back : domainFiber D E v ⊆ f '' U := (minimal v).2 ⟨hit.image f,proj v⟩ sub
  obtain ⟨z,hz,e⟩ := back (a := ⟨a,le ha⟩) ha
  exact ⟨z.val.values,⟨hz,z.property⟩,congrArg Subtype.val e⟩

/-- Lemma 8.5 for minimal center reductions of an actual subdirect
network, including a component considered on its own. -/
theorem minimal_center_solutions_subdirect [Fintype V] [Fintype A] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v)) (sd : SolutionsSubdirect net D)
    (le : E ⊆ D) (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ IsCentral (w v) B) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  classical
  apply subdirect_of_minimal_projections le minimal sat
  dsimp only
  intro v
  let : Nonempty V := ⟨v⟩
  let op := subOp (tableSolutions_closed cl)
  have special : SpecialWNU op := special_wnu_subOp (special_wnu_pi hw) _
  let f (v : V) (x : tableSolutions net D) := x.val v
  have hom (v) : AlgHom (singleAlg op) (singleAlg (w v)) (f v) := fun _ _ => rfl
  obtain ⟨s,hs⟩ := sat
  let x : tableSolutions net D := ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2⟩
  have hit : ∃ z : tableSolutions net D, ∀ v, f v z ∈ domainFiber D E v := ⟨x,hs.1⟩
  have box := central_finite_inter special (C := fun v => f v ⁻¹' domainFiber D E v)
    (fun v => central_preimage special (hom v) (solution_eval_onto sd v) (minimal v).1.2) hit
  exact central_image_onto (hw v) (hom v) (solution_eval_onto sd v) box hit

theorem minimal_pc_solutions_subdirect [Fintype V] [Fintype A] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v))) (sd : SolutionsSubdirect net D)
    (le : E ⊆ D) (minimal : ∀ v, Minimal (fun B => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D E v))
    (sat : ∃ s, NetworkSolution net E s) : SolutionsSubdirect net E := by
  classical
  apply subdirect_of_minimal_projections le minimal sat
  dsimp only
  intro v
  obtain ⟨s,hs⟩ := sat
  let x : tableSolutions net D := ⟨fun v => ⟨s v,le (hs.1 v)⟩,hs.2⟩
  let : Nonempty (tableSolutions net D) := ⟨x⟩
  let f (v : V) (x : tableSolutions net D) := x.val v
  have hom (v) : AlgHom (singleAlg (subOp (tableSolutions_closed cl))) (singleAlg (w v)) (f v) :=
    fun _ _ => rfl
  exact (pc_block_box_projection (hw v) (cf v) (bf v) hw (fun j => (minimal j).1.2)
    hom (solution_eval_onto sd) (hom v) (solution_eval_onto sd v)
    (fun i j => ⟨x,hs.1 i,hs.1 j⟩)).2

end ZhukCSP
