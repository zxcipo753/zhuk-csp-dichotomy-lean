import ZhukCSP.T3IncidenceGluing

namespace ZhukCSP

variable {V A J : Type} [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))

/-- Witnesses for the auxiliary formula in Case 2 of 9.13. The three
assignments share unmarked variables. Every marked outside incidence
has a fresh middle variable. Only copied component rows can be weakened. -/
structure CopiedComponentData (E : Domains V A) where
  original : DomainAssignment D
  copied : DomainAssignment D
  outside : DomainAssignment D
  middle : (d : T3Outside H Ω) → DomainAt D d.1.val
  fitsOriginal : InDomain original.values E
  fitsCopied : InDomain copied.values E
  fitsOutside : InDomain outside.values E
  fitsMiddle : ∀ d, (d.1.val,(middle d).val) ∈ E
  shared : ∀ v ∉ H.minVars Ω, original v = copied v ∧ copied v = outside v
  originalRows : ∀ r ∈ Ω, (net r).Satisfied original.values
  outsideRows : ∀ r ∉ Ω, (net r).Satisfied outside.values
  links : ∀ d : T3Outside H Ω, (H.con d.2.val d.1.val).r (copied d.1.val) (middle d) ∧
    (H.con d.2.val d.1.val).r (outside d.1.val) (middle d)
  stars : ∀ d : T3Outside H Ω, congruenceStar (H.con d.2.val d.1.val) (original d.1.val) (outside d.1.val)
  crosses : ∀ d : T3Outside H Ω, T3Crosses H Ω d → (t3Delta H Ω irr d.1).r (original d.1.val) (copied d.1.val)

/-- Only the exact or covered status of the copied rows changes. -/
structure CopiedComponentFormula (E : Domains V A) (W : Set Ω) extends CopiedComponentData H Ω irr E where
  copiedRows : ∀ r : Ω, r ∉ W → (net r.val).Satisfied copied.values
  shadowRows : ∀ r : Ω, r ∈ W → (net r.val).view copied ∈ relationCover
    (singleAlg (piOp fun i => w ((net r.val).scope i))) ((net r.val).typedRows D)

def markedCopyRows : Set Ω := {r | ∃ i, (net r.val).scope i ∈ H.minVars Ω}

omit [Fintype V] in
theorem CopiedComponentFormula.restore (z : CopiedComponentFormula H Ω irr E ∅) :
    NetworkSolution net E z.copied.values := by
  classical
  refine ⟨z.fitsCopied,fun r => ?_⟩
  by_cases inside : r ∈ Ω
  · exact z.copiedRows ⟨r,inside⟩ (Set.notMem_empty _)
  · apply H.saturated r (x := (net r).view z.outside) (y := (net r).view z.copied) (z.outsideRows r inside)
    intro i
    let v := (net r).scope i
    change (H.con r v).r (z.copied v) (z.outside v)
    by_cases marked : v ∈ H.minVars Ω
    · let d : T3Outside H Ω := ⟨⟨v,marked⟩,r,inside,i,rfl⟩
      exact (H.con r v).trans (z.links d).1 ((H.con r v).symm (z.links d).2)
    · rw [(z.shared v marked).2]

/-- A solution of the actual T3 network extends to the formula after
all copied rows that mention a marked variable have been weakened. -/
theorem copiedComponent_of_t3 (le : E ⊆ D) {s}
    (h : NetworkSolution (T3Network H Ω irr) (copyDomains (H.minVars Ω) E) s) :
    Nonempty (CopiedComponentFormula H Ω irr E (markedCopyRows H Ω)) := by
  classical
  let a := sideValues h.1 le false
  let b := sideValues h.1 le true
  have same (v) (off : v ∉ H.minVars Ω) : a v = b v :=
    Subtype.ext (congrArg s (copySide_agree off false true))
  refine ⟨⟨⟨a,b,b,fun d => b d.1.val,sideValues_mem h.1 le false,sideValues_mem h.1 le true,
    sideValues_mem h.1 le true,fun d => sideValues_mem h.1 le true d.1.val,
    fun v off => ⟨same v off,rfl⟩,fun r hr => t3_inside H Ω irr h le hr,
    fun r hr => t3_outside H Ω irr h le hr,
    fun d => ⟨(H.con _ _).refl _,(H.con _ _).refl _⟩,t3_star H Ω irr h le,t3_optimal H Ω irr h le⟩,
    ?_,fun r _ => t3_shadow H Ω irr h le r⟩⟩
  intro r off
  have eqn : (net r.val).view a = (net r.val).view b := funext fun i =>
    same _ (fun hi => off ⟨i,hi⟩)
  exact (congrArg (· ∈ (net r.val).typedRows D) eqn).mp (t3_inside H Ω irr h le r.property)

end ZhukCSP
