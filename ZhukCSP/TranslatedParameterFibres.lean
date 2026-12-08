import ZhukCSP.FullLinearParameterFibres

namespace ZhukCSP.Simplified

/-- Subtracting the origin in each prime coordinate describes the same
class in a translated chart, including when there are no coordinates. -/
theorem based_chart_value {X : StrategyCarrier m} (P : LinearQuotientChart X) (o a : X) (y : P.group) :
    P.classOf a = P.classOf o + y ↔ ∀ i, (basedCoordinate (P.coord i) o).label a = y.val i := by
  constructor
  · intro h i
    have e := congrFun (congrArg Subtype.val h) i
    exact sub_eq_iff_eq_add.mpr (e.trans (add_comm _ _))
  · intro h; apply Subtype.ext; funext i
    exact (sub_eq_iff_eq_add.mp (h i)).trans (add_comm _ _)

variable {V J A G : Type} [Fintype A] [AddCommGroup G] {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} {hw : ∀ v, SpecialWNU (w v)}
    (P : ∀ v, LinearQuotientChart (domainAlg hw v)) {net : J → Table V A}

/-- Empty-row case of 44 in an affine parameterization with arbitrary
constant term. Translating the quotient coordinates at representatives
of that term reduces it to the additive parameter theorem. -/
theorem affine_quotient_empty_row (offset : (v : V) → (P v).group)
    (φ : G →+ ((v : V) → (P v).group)) (r : J) (cl : (net r).CompatibleOn D w) (g₀ : G)
    (miss : ¬ ∃ t ∈ (net r).typedRows D, ∀ j,
      (P ((net r).scope j)).classOf (t j) = (offset + φ g₀) ((net r).scope j))
    (weak : ∀ g, ∃ x : DomainAssignment D, readClasses P x = offset + φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readClasses P x = offset + φ g}
    U = ∅ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ U = {g | f g = c} := by
  classical
  choose o ho using fun v => (offset v).property
  have eo (v) : (P v).classOf (o v) = offset v := Subtype.ext (ho v)
  let c (v) (i : (P v).Index) := basedCoordinate ((P v).coord i) (o v)
  let _ (v : V) : Fintype (P v).Index := (P v).finite
  let ψ := (includeClasses P).comp φ
  have atClass (v) (x : DomainAt D v) (g : G) :
      (P v).classOf x = (offset + φ g) v ↔ ∀ i, (c v i).label x = (ψ g v) i := by
    change (P v).classOf x = offset v + φ g v ↔ _
    rw [← eo v]
    exact based_chart_value _ _ _ _
  have reads (x : DomainAssignment D) (g : G) :
      readClasses P x = offset + φ g ↔ readColumns c x = ψ g := by
    exact ⟨fun h => funext (fun v => funext ((atClass v (x v) g).mp (congrFun h v))),
      fun h => funext (fun v => (atClass v (x v) g).mpr (congrFun (congrFun h v)))⟩
  have same : {g | ∃ x ∈ tableSolutions net D, readClasses P x = offset + φ g} =
      {g | ∃ x ∈ tableSolutions net D, readColumns c x = ψ g} :=
    Set.ext (fun g => ⟨fun ⟨x,h,e⟩ => ⟨x,h,(reads x g).mp e⟩,fun ⟨x,h,e⟩ => ⟨x,h,(reads x g).mpr e⟩⟩)
  dsimp only; rw [same]
  apply prime_coordinate_empty_row c (fun v => (hw v).1.2.1) r cl ψ g₀
  · rintro ⟨x,hx,e⟩
    exact miss ⟨x,hx,fun j => (atClass _ (x j) _).mpr (congrFun (congrFun e j))⟩
  · intro g; obtain ⟨x,h,rest⟩ := weak g
    exact ⟨x,(reads x g).mp h,rest⟩

/-- A homomorphism of idempotent sum operations is an affine map, with
the image of zero as its translation. -/
theorem sum_hom_affine_part {G H : Type} [AddCommGroup G] [AddCommGroup H] {φ : G → H}
    (hg : Idempotent (sumOp (K := G) (m+2))) (hh : Idempotent (sumOp (K := H) (m+2)))
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (K := H) (m+2))) φ) :
    ∃ f : G →+ H, ∀ g, φ g = φ 0 + f g := by
  let f : G →+ H := {
    toFun := fun g => φ g - φ 0
    map_zero' := sub_self _
    map_add' := by
      intro a b
      have e := sum_label_heap hh hom a 0 b
      rw [show heapMinor (sumOp (m+2)) a 0 b = a-0+b from sum_heap_minor m hg ..,sub_zero] at e
      rw [e]; abel }
  exact ⟨f,fun g => by change φ g = φ 0 + (φ g - φ 0); abel⟩

theorem class_sum_idem : Idempotent (sumOp (K := (v : V) → (P v).group) (m+2)) := by
  intro z; funext v; apply Subtype.ext; funext i
  let ev : ((v : V) → (P v).group) →+ ZMod ((P v).coord i).prime :=
    { toFun := fun y => (y v).val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (map_sum ev (fun _ : Fin (m+2) => z) Finset.univ).trans
    ((special_wnu_image (hw v) ((P v).coord i).hom ((P v).coord i).onto).1.2.1 _)

/-- The original sum-operation homomorphism formulation, with no
origin-preservation assumption on the parameter map. -/
theorem sum_hom_quotient_empty_row {φ : G → ((v : V) → (P v).group)}
    (hg : Idempotent (sumOp (K := G) (m+2)))
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    (r : J) (cl : (net r).CompatibleOn D w) (g₀ : G)
    (miss : ¬ ∃ t ∈ (net r).typedRows D, ∀ j, (P ((net r).scope j)).classOf (t j) = φ g₀ ((net r).scope j))
    (weak : ∀ g, ∃ x : DomainAssignment D, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readClasses P x = φ g}
    U = ∅ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ U = {g | f g = c} := by
  obtain ⟨f,law⟩ := sum_hom_affine_part hg (class_sum_idem P) hom
  simpa only [← law] using affine_quotient_empty_row P (φ 0) f r cl g₀ (by simpa only [← law] using miss)
    (by simpa only [← law] using weak)

theorem classes_hom : AlgHom (singleAlg (piOp w)) (singleAlg (sumOp (m+2))) (readClasses P) := by
  rintro ⟨⟩ x; funext v; apply Subtype.ext; funext i
  let ev : ((v : V) → (P v).group) →+ ZMod ((P v).coord i).prime :=
    { toFun := fun y => (y v).val i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (((P v).coord i).hom () (fun k => x k v)).trans (map_sum ev (readClasses P ∘ x) Finset.univ).symm

/-- Connected case for arbitrary sum-operation homomorphisms into the
product of the original linear quotients. -/
theorem sum_hom_quotient_connected {φ : G → ((v : V) → (P v).group)}
    (hg : Idempotent (sumOp (K := G) (m+2)))
    (hom : AlgHom (singleAlg (sumOp (K := G) (m+2))) (singleAlg (sumOp (m+2))) φ)
    (H : RectangularIncidences net D w) (cc : CycleConsistent net D) (linked : InstanceLinked net D)
    (conn : ConnectedIncidences H) (cl : ∀ r, (net r).CompatibleOn D w) (r : J) (i : Fin (net r).arity)
    (weak : ∀ g r, ∃ x : DomainAssignment D, readClasses P x = φ g ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    let U := {g | ∃ x ∈ tableSolutions net D, readClasses P x = φ g}
    U = ∅ ∨ U = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (f : G →+ ZMod p) (c : ZMod p),
      Function.Surjective f ∧ U = {g | f g = c} :=
  connected_parameter_hyperplane (readClasses P) φ hg (classes_hom P) hom H cc linked conn cl hw r i weak

end ZhukCSP.Simplified
