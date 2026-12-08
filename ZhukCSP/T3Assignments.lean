import ZhukCSP.CrucialCoverTransformations

namespace ZhukCSP

variable [Finite V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

noncomputable abbrev T3Network (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) :=
  fun k => (t3Rows H Ω irr k).table net w

noncomputable def sideValues {S : Set V} {s : CopyVar S → A} (inside : InDomain s (copyDomains S E))
    (le : E ⊆ D) (b : Bool) : DomainAssignment D := fun v =>
  ⟨s (copySide S b v),le (by simpa using mem_copyDomains.mp (inside (copySide S b v)))⟩

omit [DecidableEq A] [DecidableEq V] in
theorem sideValues_mem {S : Set V} {s : CopyVar S → A} (inside : InDomain s (copyDomains S E))
    (le : E ⊆ D) (b : Bool) (v : V) : (v,(sideValues inside le b v).val) ∈ E := by
  simpa [sideValues] using mem_copyDomains.mp (inside (copySide S b v))

omit [DecidableEq A] [DecidableEq V] in
theorem link_sideValues {S : Set V} {s : CopyVar S → A} (inside : InDomain s (copyDomains S E))
    (le : E ⊆ D) (x : S) {R : DomainAt D x → DomainAt D x → Prop} (refl : ∀ a, R a a)
    (h : ((CopyRow.link x R refl).table net w).Satisfied s) :
    R (sideValues inside le false x.val) (sideValues inside le true x.val) := by
  classical
  obtain ⟨a,b,ha,hb,hab⟩ := (CopyRow.link_iff w x R refl s).mp h
  have ea : a = sideValues inside le false x.val := Subtype.ext (by simpa [sideValues,copySide,x.property] using ha)
  have eb : b = sideValues inside le true x.val := Subtype.ext (by simpa [sideValues,copySide,x.property] using hb)
  exact ea ▸ eb ▸ hab

variable (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))

theorem t3_inside {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) {r} (hr : r ∈ Ω) : (net r).Satisfied (sideValues h.1 le false).values := by
  classical
  have ss := h.2 (.inl (.inl r))
  change ((t3Rows H Ω irr (.inl (.inl r))).table net w).Satisfied s at ss
  have eqn : t3Rows H Ω irr (.inl (.inl r)) = .original r false := by simp [t3Rows,hr]
  rw [eqn] at ss
  exact ss

theorem t3_outside {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) {r} (hr : r ∉ Ω) : (net r).Satisfied (sideValues h.1 le true).values := by
  classical
  have ss := h.2 (.inl (.inl r))
  change ((t3Rows H Ω irr (.inl (.inl r))).table net w).Satisfied s at ss
  have eqn : t3Rows H Ω irr (.inl (.inl r)) = .original r true := by simp [t3Rows,hr]
  rw [eqn] at ss
  exact ss

theorem t3_shadow {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) (r : Ω) :
    (net r.val).view (sideValues h.1 le true) ∈ relationCover
      (singleAlg (piOp fun i => w ((net r.val).scope i))) ((net r.val).typedRows D) :=
  ((net r.val).mem_onScope _ _).mp (h.2 (.inl (.inr r)))

theorem t3_star {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) (d : T3Outside H Ω) :
    congruenceStar (H.con d.2.val d.1.val) (sideValues h.1 le false d.1.val) (sideValues h.1 le true d.1.val) :=
  link_sideValues (net := net) (w := w) h.1 le d.1 _ (h.2 (.inr (.inl d)))

theorem t3_optimal {s} (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s)
    (le : E ⊆ D) (d : T3Outside H Ω) (cross : T3Crosses H Ω d) :
    (t3Delta H Ω irr d.1).r (sideValues h.1 le false d.1.val) (sideValues h.1 le true d.1.val) :=
  link_sideValues (net := net) (w := w) h.1 le d.1 _ (h.2 (.inr (.inr ⟨d,cross⟩)))

end ZhukCSP
