import ZhukCSP.T3RectangularPaths

namespace ZhukCSP

/-- The uniform-incidence case of 9.13, with the outside-incidence
strict inequalities explicit. If every component variable is marked, a
crucial witness satisfies every shadow. A reduced component solution
matching its value at one variable has the same quotient labels at all
boundary variables and can be glued into the witness. -/
theorem t3_absence_uniform_component [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))
    (cl : ∀ r, (net r).CompatibleOn D w) (inj : ∀ r ∈ Ω, Function.Injective (net r).scope)
    (cc : CycleConsistent (fun r : Ω => net r.val) D) (nf : ¬ Fragmented (fun r : Ω => net r.val))
    (uniform : ∀ (r : Ω) (i : Fin (net r.val).arity), H.con r.val ((net r.val).scope i) =
      valueCongruence (fun k : Ω => cl k.val) cc ((net r.val).scope i))
    (outside : ∀ (v : H.minVars Ω) (r : J), r ∉ Ω → (net r).mentions v.val →
      StrictCongruenceAbove (valueCongruence (fun k : Ω => cl k.val) cc v.val).r (H.con r v.val))
    {z : V} (here : Occurs (fun r : Ω => net r.val) z) (le : E ⊆ D) (cr : CrucialIn net D E w)
    (sd : SolutionsSubdirect (fun r : Ω => net r.val) E) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s := by
  classical
  by_cases has : ∃ v, Occurs (fun r : Ω => net r.val) v ∧ v ∉ H.minVars Ω
  · obtain ⟨v,hv,off⟩ := has
    exact t3_absence_rectangular_paths H Ω irr cl inj cc nf uniform outside hv off le cr.1
  obtain ⟨k,i₀,hi₀⟩ := here
  obtain ⟨x,hx,rest,_,cover⟩ := cr.2 k.val
  obtain ⟨s,hs,atZ⟩ := sd z _ (hx z)
  let y : DomainAssignment D := fun v => ⟨s v,le (hs.1 v)⟩
  let active := Occurs (fun r : Ω => net r.val)
  let both (v : V) := if active v then y v else x v
  have shadow (r : Ω) : (net r.val).view x ∈ relationCover
      (singleAlg (piOp fun l => w ((net r.val).scope l))) ((net r.val).typedRows D) := by
    by_cases e : r.val = k.val
    · rw [e]; exact cover
    · exact subset_relationCover _ _ (rest r.val e)
  exfalso; apply cr.1
  refine ⟨DomainAssignment.values both,fun v => ?_,fun r => ?_⟩
  · by_cases yes : active v
    · simpa [DomainAssignment.values,both,yes,y] using hs.1 v
    · simpa [DomainAssignment.values,both,yes] using hx v
  · by_cases inside : r ∈ Ω
    · have e : (net r).view both = (net r).view y := funext fun i =>
        ite_eq_left (show active ((net r).scope i) from ⟨⟨r,inside⟩,i,rfl⟩)
      exact (congrArg (fun q => q ∈ (net r).typedRows D) e).mpr (hs.2 ⟨r,inside⟩)
    · apply H.saturated r (x := (net r).view x) (y := (net r).view both)
        (rest r fun e => inside (e.symm ▸ k.property))
      intro i
      let v := (net r).scope i
      change (H.con r v).r (both v) (x v)
      by_cases yes : active v
      · rw [show both v = y v from ite_eq_left yes]
        have mark : v ∈ H.minVars Ω := Classical.byContradiction fun off => has ⟨v,yes,off⟩
        obtain ⟨p⟩ := walk_of_not_fragmented nf (show active z from ⟨k,i₀,hi₀⟩) yes
        apply (component_least_successor H Ω irr cl cc uniform yes).2 _ (outside ⟨v,mark⟩ r inside ⟨i,rfl⟩)
        apply component_shadow_path H Ω irr cl inj cc uniform y x (fun r => hs.2 r) shadow p
        rw [show y z = x z from Subtype.ext atZ]
      · rw [show both v = x v from ite_eq_right yes]

end ZhukCSP
