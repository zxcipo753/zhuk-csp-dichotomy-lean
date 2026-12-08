import ZhukCSP.ComponentShadowPaths
import ZhukCSP.T3IncidenceGluing

namespace ZhukCSP

/-- The path case of 9.13. All incidence congruences inside the component
are its walk congruences. Outside incidences at marked variables are strict
supercongruences. From one unmarked variable, original and shadow rows
propagate equality modulo the least strict supercongruence to every copy. -/
theorem t3_absence_rectangular_paths [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))
    (cl : ∀ r, (net r).CompatibleOn D w) (inj : ∀ r ∈ Ω, Function.Injective (net r).scope)
    (cc : CycleConsistent (fun r : Ω => net r.val) D) (nf : ¬ Fragmented (fun r : Ω => net r.val))
    (uniform : ∀ (r : Ω) (i : Fin (net r.val).arity), H.con r.val ((net r.val).scope i) =
      valueCongruence (fun k : Ω => cl k.val) cc ((net r.val).scope i))
    (outside : ∀ (v : H.minVars Ω) (r : J), r ∉ Ω → (net r).mentions v.val →
      StrictCongruenceAbove (valueCongruence (fun k : Ω => cl k.val) cc v.val).r (H.con r v.val))
    {z : V} (here : Occurs (fun r : Ω => net r.val) z) (unmarked : z ∉ H.minVars Ω)
    (le : E ⊆ D) (bad : ¬ ∃ s, NetworkSolution net E s) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s := by
  classical
  rintro ⟨s,hs⟩
  let old := sideValues hs.1 le false
  let new := sideValues hs.1 le true
  have start : old z = new z := Subtype.ext (congrArg s (copySide_agree unmarked false true))
  refine bad ⟨old.values,fun v => sideValues_mem hs.1 le false v,fun r => ?_⟩
  by_cases inside : r ∈ Ω
  · exact t3_inside H Ω irr hs le inside
  · apply H.saturated r (x := (net r).view new) (y := (net r).view old) (t3_outside H Ω irr hs le inside)
    intro i
    let v := (net r).scope i
    change (H.con r v).r (old v) (new v)
    by_cases mark : v ∈ H.minVars Ω
    · have marked := mark
      obtain ⟨k,hk,⟨j,ej⟩,_⟩ := mark
      obtain ⟨p⟩ := walk_of_not_fragmented nf here (show Occurs (fun r : Ω => net r.val) v from ⟨⟨k,hk⟩,j,ej⟩)
      have least := component_least_successor H Ω irr cl cc uniform
        (show Occurs (fun r : Ω => net r.val) v from ⟨⟨k,hk⟩,j,ej⟩)
      apply least.2 _ (outside ⟨v,marked⟩ r inside ⟨i,rfl⟩)
      apply component_shadow_path H Ω irr cl inj cc uniform old new
        (fun r => t3_inside H Ω irr hs le r.property) (t3_shadow H Ω irr hs le) p
      rw [start]
    · rw [show old v = new v from Subtype.ext (congrArg s (copySide_agree mark false true))]

end ZhukCSP
