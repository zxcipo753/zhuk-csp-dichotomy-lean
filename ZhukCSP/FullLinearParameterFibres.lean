import ZhukCSP.LinearQuotientCoordinates
import ZhukCSP.ConnectedParameterLifting
import ZhukCSP.LocalTreeHistories

namespace ZhukCSP.Simplified

variable {V A J : Type} [Fintype A] {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    {hw : ∀ v, SpecialWNU (w v)} (P : ∀ v, LinearQuotientChart (domainAlg hw v))

noncomputable def readClasses (x : DomainAssignment D) (v : V) : (P v).group := (P v).classOf (x v)

def includeClasses : ((v : V) → (P v).group) →+ ((v : V) → (P v).Labels) where
  toFun y v := (y v).val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem readClasses_iff (x : DomainAssignment D) (y : (v : V) → (P v).group) :
    readClasses P x = y ↔ readColumns (fun v => (P v).coord) x = includeClasses P y :=
  ⟨fun h => congrArg (includeClasses P) h,fun h => funext (fun v => Subtype.ext (congrFun h v))⟩

variable {G : Type} [AddCommGroup G] {net : J → Table V A} (φ : G →+ ((v : V) → (P v).group))

theorem class_fibre_parameters :
    {g | ∃ x ∈ tableSolutions net D, readClasses P x = φ g} =
      {g | ∃ x ∈ tableSolutions net D, readColumns (fun v => (P v).coord) x = (includeClasses P).comp φ g} :=
  Set.ext (fun g => ⟨fun ⟨x,h,e⟩ => ⟨x,h,(readClasses_iff P x (φ g)).mp e⟩,
    fun ⟨x,h,e⟩ => ⟨x,h,(readClasses_iff P x (φ g)).mpr e⟩⟩)

/-- Empty-row case of 44 for the actual quotient from (4) and (5).
The source may be any abelian parameter group and the parameter map
may have a kernel. A chart exists for each choice of origins. -/
theorem quotient_empty_row_hyperplane (r : J) (cl : (net r).CompatibleOn D w) (g₀ : G)
    (miss : ¬ ∃ t ∈ (net r).typedRows D, ∀ j, (P ((net r).scope j)).classOf (t j) = φ g₀ ((net r).scope j))
    (weak : ∀ g, ∃ x : DomainAssignment D, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readClasses P x = φ g}
    U = ∅ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ U = {g | f g = c} := by
  let _ (v : V) : Fintype (P v).Index := (P v).finite
  dsimp only
  rw [class_fibre_parameters P φ]
  apply prime_coordinate_empty_row (fun v => (P v).coord) (fun v => (hw v).1.2.1)
    r cl ((includeClasses P).comp φ) g₀
  · rintro ⟨t,ht,eqn⟩
    exact miss ⟨t,ht,fun j => Subtype.ext (congrFun eqn j)⟩
  · intro g; obtain ⟨x,h,rest⟩ := weak g
    exact ⟨x,(readClasses_iff P x (φ g)).mp h,rest⟩

/-- The connected original-instance case of 44 with the same quotient.
Every weakened row supplies its assignments in the specified parameter
class, so all critical tuples and the prime incidence are constructed. -/
theorem quotient_connected_hyperplane (idem : Idempotent (sumOp (K := G) (m+2)))
    (H : RectangularIncidences net D w) (cc : CycleConsistent net D) (linked : InstanceLinked net D)
    (conn : ConnectedIncidences H) (cl : ∀ r, (net r).CompatibleOn D w)
    (r : J) (i : Fin (net r).arity)
    (weak : ∀ g r, ∃ x : DomainAssignment D, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g = c} := by
  let ψ := (includeClasses P).comp φ
  let read := readColumns (fun v => (P v).coord)
  have hread : AlgHom (singleAlg (piOp w)) (singleAlg (sumOp (m+2))) read := by
    rintro ⟨⟩ x; funext v j
    let f : ((v : V) → (P v).Labels) →+ ZMod ((P v).coord j).prime :=
      { toFun := fun b => b v j, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact (((P v).coord j).hom () (fun k => x k v)).trans (map_sum f (read ∘ x) Finset.univ).symm
  dsimp only
  rw [class_fibre_parameters P φ]
  apply connected_parameter_hyperplane read ψ idem hread (fun _ x => map_sum ψ x Finset.univ)
    H cc linked conn cl hw r i
  intro g s; obtain ⟨x,h,rest⟩ := weak g s
  exact ⟨x,(readClasses_iff P x (φ g)).mp h,rest⟩

end ZhukCSP.Simplified
