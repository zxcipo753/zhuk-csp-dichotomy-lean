import ZhukCSP.T3Assignments
import ZhukCSP.StrategyBoxes

namespace ZhukCSP

variable [Finite V] [Fintype A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (u : V) (θ φ : Congruence (singleAlg (w u)))

noncomputable abbrev T2Network := fun k => (t2Rows H u θ φ k).table net w

/-- The auxiliary three-variable pp condition used in 9.11: a common
reduced parent value compatible with the two chosen incidence classes
and with the remaining incidences reconstructs an original solution. -/
theorem t2_glue_parent (le : E ⊆ D) {s} (h : NetworkSolution (T2Network H u θ φ) (copyDomains {u} E) s)
    (c : DomainAt D u) (hc : (u,c.val) ∈ E)
    (left : θ.r c (sideValues h.1 le false u)) (right : φ.r c (sideValues h.1 le true u))
    (other : ∀ k : T2Other H u θ φ, (H.con k.val u).r c (sideValues h.1 le false u)) :
    ∃ y, NetworkSolution net E y := by
  classical
  let old := sideValues h.1 le false
  let t : DomainAssignment D := Function.update old u c
  refine ⟨t.values,⟨fun v => ?_,fun r => ?_⟩⟩
  · by_cases e : v=u
    · subst v; simpa [DomainAssignment.values,t] using hc
    · simpa [DomainAssignment.values,t,e,old] using sideValues_mem h.1 le false v
  · let b := decide ((net r).mentions u ∧ (H.con r u).r = φ.r)
    have src : (net r).Satisfied (sideValues h.1 le b).values := by
      have ss := h.2 (.inl (.inl r))
      change ((t2Rows H u θ φ (.inl (.inl r))).table net w).Satisfied s at ss
      have eqn : t2Rows H u θ φ (.inl (.inl r)) = .original r b := by
        by_cases e : (net r).mentions u ∧ (H.con r u).r = φ.r <;> simp [t2Rows,b,e]
      rw [eqn] at ss
      exact ss
    apply H.saturated r (x := (net r).view (sideValues h.1 le b)) (y := (net r).view t) src
    have agree (v) (occ : (net r).mentions v) :
        (H.con r v).r (t v) (sideValues h.1 le b v) := by
      by_cases e : v=u
      · subst v; rw [show t u = c from Function.update_self ..]
        by_cases eqφ : (H.con r u).r = φ.r
        · have eb : b = true := by simp [b,occ,eqφ]
          rw [eb,eqφ]; exact right
        · have eb : b = false := by simp [b,eqφ]
          rw [eb]
          by_cases eqθ : (H.con r u).r = θ.r
          · rw [eqθ]; exact left
          · exact other ⟨r,occ,eqθ,eqφ⟩
      · have eqn : t v = sideValues h.1 le b v := by
          rw [show t v = old v from Function.update_of_ne e ..]
          exact Subtype.ext (congrArg s (copySide_agree (S := ({u} : Set V)) e false b))
        rw [eqn]
    exact fun i => agree _ ⟨i,rfl⟩

/-- A hypothetical solution after T2, when the original box is empty,
supplies a pair in both stars and every remaining incidence congruence,
outside both original incidence congruences. -/
theorem t2_missing_pair (le : E ⊆ D) (bad : ¬ ∃ s, NetworkSolution net E s)
    {s} (h : NetworkSolution (T2Network H u θ φ) (copyDomains {u} E) s) :
    ∃ a ∈ domainFiber D E u, ∃ b ∈ domainFiber D E u, congruenceStar θ a b ∧ congruenceStar φ a b ∧
      (∀ k : T2Other H u θ φ, (H.con k.val u).r a b) ∧ ¬ θ.r a b ∧ ¬ φ.r a b := by
  let x : ({u} : Set V) := ⟨u,rfl⟩
  let a := sideValues h.1 le false u
  let b := sideValues h.1 le true u
  have ha := sideValues_mem h.1 le false u
  have hb := sideValues_mem h.1 le true u
  have all (k : T2Other H u θ φ) : (H.con k.val u).r a b :=
    link_sideValues (net := net) (w := w) h.1 le x _ (h.2 (.inr k))
  exact ⟨a,ha,b,hb,link_sideValues (net := net) (w := w) h.1 le x _ (h.2 (.inl (.inr false))),
    link_sideValues (net := net) (w := w) h.1 le x _ (h.2 (.inl (.inr true))),all,
    fun e => bad (t2_glue_parent H u θ φ le h b hb (θ.symm e) (φ.refl b) (fun k => (H.con k.val u).symm (all k))),
    fun e => bad (t2_glue_parent H u θ φ le h a ha (θ.refl a) e (fun k => (H.con k.val u).refl a))⟩

theorem t2_absence_of_star_intersection (le : E ⊆ D) (bad : ¬ ∃ s, NetworkSolution net E s)
    (separate : ∀ a ∈ domainFiber D E u, ∀ b ∈ domainFiber D E u, congruenceStar θ a b →
      congruenceStar φ a b → (∀ k : T2Other H u θ φ, (H.con k.val u).r a b) → θ.r a b ∨ φ.r a b) :
    ¬ ∃ s, NetworkSolution (T2Network H u θ φ) (copyDomains {u} E) s := by
  rintro ⟨s,h⟩
  obtain ⟨a,ha,b,hb,s1,s2,others,n1,n2⟩ := t2_missing_pair H u θ φ le bad h
  exact (separate a ha b hb s1 s2 others).elim n1 n2

end ZhukCSP
