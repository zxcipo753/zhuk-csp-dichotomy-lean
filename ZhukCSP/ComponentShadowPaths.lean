import ZhukCSP.ComponentIncidences

namespace ZhukCSP

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (H : RectangularIncidences net D w) (Ω : Set J)
    (irr : ∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v))
    (cl : ∀ r, (net r).CompatibleOn D w) (inj : ∀ r ∈ Ω, Function.Injective (net r).scope)
    (cc : CycleConsistent (fun r : Ω => net r.val) D)
    (uniform : ∀ (r : Ω) (i : Fin (net r.val).arity), H.con r.val ((net r.val).scope i) =
      valueCongruence (fun k : Ω => cl k.val) cc ((net r.val).scope i))

include H irr uniform in
/-- In the uniform-link case the walk congruence has a least strict
supercongruence at every occurring variable. -/
theorem component_least_successor {v} (hv : Occurs (fun r : Ω => net r.val) v) :
    let γ := valueCongruence (fun k : Ω => cl k.val) cc v
    LeastCongruenceAbove γ.r (congruenceSuccessor γ) := by
  obtain ⟨r,i,rfl⟩ := hv
  dsimp only
  apply congruenceSuccessor_least
  rw [← uniform r i]
  exact irr r.val _ ⟨i,rfl⟩

include H irr inj uniform in
/-- Equality in the successor quotient propagates between two assignments
along an arbitrary walk. Only one assignment must satisfy the original
rows. The other may use their compatible covers everywhere. -/
theorem component_shadow_path (old new : DomainAssignment D)
    (original : ∀ r : Ω, (net r.val).Satisfied old.values)
    (shadow : ∀ r : Ω, (net r.val).view new ∈ relationCover
      (singleAlg (piOp fun l => w ((net r.val).scope l))) ((net r.val).typedRows D))
    {u v} (p : Walk (fun r : Ω => net r.val) u v) :
    let σ := fun a => congruenceSuccessor (valueCongruence (fun k : Ω => cl k.val) cc a)
    (σ u).r (old u) (new u) → (σ v).r (old v) (new v) := by
  let γ := valueCongruence (fun k : Ω => cl k.val) cc
  let σ := fun v => congruenceSuccessor (γ v)
  have least (r : Ω) (i : Fin (net r.val).arity) :
      LeastCongruenceAbove (γ ((net r.val).scope i)).r (σ ((net r.val).scope i)) :=
    component_least_successor H Ω irr cl cc uniform ⟨r,i,rfl⟩
  have eqn (r : Ω) (i j : Fin (net r.val).arity) (ne : j ≠ i) :
      Shared ((net r.val).pairImage D i j) = (γ ((net r.val).scope i)).r := by
    rw [← show H.con r.val ((net r.val).scope i) = γ _ from uniform r i]
    apply pairImage_incidence H r ne (inj r.val r.property)
    rw [uniform r i]; exact fun _ _ h => h
  change (σ u).r (old u) (new u) → (σ v).r (old v) (new v)
  induction p with
  | nil => exact id
  | step r i j _ ih =>
    intro h
    by_cases e : j = i
    · subst j; exact ih h
    · apply (net r.val).shadow_transports (cl r.val) e (pairImage_subdirect cc.1 r i j)
          (pairImage_rectangular H r e ((eqn r i j e).trans (congrArg (fun θ => θ.r) (uniform r i)).symm))
          (σ := σ _) (τ := σ _) (eqn r i j e ▸ least r i) (x := (net r.val).view old) (y := (net r.val).view new)
      · rw [(net r.val).pairImage_flip,eqn r j i (Ne.symm e)]; exact least r j
      · exact original r
      · exact shadow r
      · exact ih h

end ZhukCSP
