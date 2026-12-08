import ZhukCSP.T3Gluing

namespace ZhukCSP

variable [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))

/-- The simultaneous binary tests actually posted between the two copies. -/
def T3Allowed (x : H.minVars Ω) (a b : DomainAt D x.val) :=
  ∀ r : {r : J // r ∉ Ω ∧ (net r).mentions x.val},
    congruenceStar (H.con r.val x.val) a b ∧
    (T3Crosses H Ω ⟨x,r⟩ → (t3Delta H Ω irr x).r a b)

theorem t3_allowed_of_solution {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) (x : H.minVars Ω) :
    T3Allowed H Ω irr x (sideValues h.1 le false x.val) (sideValues h.1 le true x.val) :=
  fun r => ⟨t3_star H Ω irr h le ⟨x,r⟩,t3_optimal H Ω irr h le ⟨x,r⟩⟩

/-- A multi-variable case of 9.13. Choose which copy to retain at each
marked variable. At every incidence that changes, the posted link tests on
the reduced domain must imply the incidence congruence. This condition is a
finite binary-relation inclusion on each scope. -/
theorem t3_glue_by_incidences (le : E ⊆ D) (keepOld : V → Bool)
    (tests : ∀ (x : H.minVars Ω) (r : J), (net r).mentions x.val →
      ((r ∈ Ω ∧ keepOld x.val = false) ∨ (r ∉ Ω ∧ keepOld x.val = true)) →
      ∀ a ∈ domainFiber D E x.val, ∀ b ∈ domainFiber D E x.val,
        T3Allowed H Ω irr x a b → (H.con r x.val).r a b)
    {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s) :
    ∃ y, NetworkSolution net E y := by
  classical
  let old := sideValues h.1 le false
  let new := sideValues h.1 le true
  let y (v : V) := if keepOld v then old v else new v
  have same (v) (off : v ∉ H.minVars Ω) : old v = new v :=
    Subtype.ext (congrArg s (copySide_agree off false true))
  have switch (r : J) (v) (occ : (net r).mentions v)
      (cross : (r ∈ Ω ∧ keepOld v = false) ∨ (r ∉ Ω ∧ keepOld v = true)) :
      (H.con r v).r (old v) (new v) := by
    by_cases marked : v ∈ H.minVars Ω
    · exact tests ⟨v,marked⟩ r occ cross _ (sideValues_mem h.1 le false v) _ (sideValues_mem h.1 le true v)
        (t3_allowed_of_solution H Ω irr h le ⟨v,marked⟩)
    · rw [same v marked]
  refine ⟨fun v => (y v).val,⟨fun v => ?_,fun r => ?_⟩⟩
  · cases e : keepOld v <;> simp only [y,e,Bool.false_eq_true,ite_false,ite_true]
    · exact sideValues_mem h.1 le true v
    · exact sideValues_mem h.1 le false v
  · by_cases inside : r ∈ Ω
    · apply H.saturated r (x := (net r).view old) (y := (net r).view y) (t3_inside H Ω irr h le inside)
      intro i
      let v := (net r).scope i
      change (H.con r v).r (y v) (old v)
      cases e : keepOld v
      · exact (show y v = new v by simp [y,e]).symm ▸
          (H.con r v).symm (switch r v ⟨i,rfl⟩ (Or.inl ⟨inside,e⟩))
      · rw [show y v = old v by simp [y,e]]
    · apply H.saturated r (x := (net r).view new) (y := (net r).view y) (t3_outside H Ω irr h le inside)
      intro i
      let v := (net r).scope i
      change (H.con r v).r (y v) (new v)
      cases e : keepOld v
      · rw [show y v = new v by simp [y,e]]
      · exact (show y v = old v by simp [y,e]).symm ▸ switch r v ⟨i,rfl⟩ (Or.inr ⟨inside,e⟩)

theorem t3_absence_of_incidence_tests (le : E ⊆ D) (bad : ¬ ∃ s, NetworkSolution net E s)
    (keepOld : V → Bool) (tests : ∀ (x : H.minVars Ω) (r : J), (net r).mentions x.val →
      ((r ∈ Ω ∧ keepOld x.val = false) ∨ (r ∉ Ω ∧ keepOld x.val = true)) →
      ∀ a ∈ domainFiber D E x.val, ∀ b ∈ domainFiber D E x.val,
        T3Allowed H Ω irr x a b → (H.con r x.val).r a b) :
    ¬ ∃ s, NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s :=
  fun ⟨_,h⟩ => bad (t3_glue_by_incidences H Ω irr le keepOld tests h)

end ZhukCSP
