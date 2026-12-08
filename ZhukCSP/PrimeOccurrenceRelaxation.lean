import ZhukCSP.NetworkLifting
import ZhukCSP.CriticalRowBridges

namespace ZhukCSP.Simplified

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

theorem incidence_canonical (H : RectangularIncidences net D w) (one : OneConsistent net D)
    (cl : ∀ r, (net r).CompatibleOn D w) (r : J) (i : Fin (net r).arity) :
    H.con r ((net r).scope i) = rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total one r i) (H.rect r i) := by
  have extn {S : Signature} {X : Type} {M : Alg S X} {θ φ : Congruence M} (eqn : ∀ a b, θ.r a b ↔ φ.r a b) : θ = φ := by
    obtain ⟨θ,_⟩ := θ; obtain ⟨φ,_⟩ := φ
    cases Setoid.ext eqn; rfl
  exact extn (H.shared r i)

/-- A perfect incidence yields a compatible labelled network on the original
assignments. Its projection is precisely the star weakening of that row. -/
theorem prime_occurrence (cl : ∀ r, (net r).CompatibleOn D w) (one : OneConsistent net D)
    (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (L : PrimeBridgeLabel (rectangularCongruence ((net r).compatible_splitRow i (cl r))
      (splitRow_left_total one r i) rect) p) :
    ∃ S : LabelledRelaxation (piOp w) (tableSolutions net D) p, ∀ x : DomainAssignment D,
      (∃ z, S.rel x z) ↔ (∀ j, j ≠ r → (net j).Satisfied x.values) ∧
        ∃ a, congruenceStar (rectangularCongruence ((net r).compatible_splitRow i (cl r))
          (splitRow_left_total one r i) rect) (x ((net r).scope i)) a ∧
          (net r).splitRow D i a ((net r).tailOf i x) := by
  let R := (net r).splitRow D i
  let u := (net r).scope i
  let ext := {x : DomainAssignment D | ∀ j, j ≠ r → (net j).Satisfied x.values}
  let tail := (net r).tailOf (D := D) i
  let P := SplitWitness L ext (fun x : DomainAssignment D => x u) tail R
  refine ⟨⟨P,?_,?_⟩,split_projection_iff L ext _ tail R⟩
  · intro s x z h
    choose a ha hz using fun j => (h j).2
    exact ⟨table_external_closed cl r s x (fun k => (h k).1),w u a,
      (net r).compatible_splitRow i (cl r) s _ _ ha,L.closed _ _ _ hz⟩
  · intro x
    rw [show P x 0 ↔ x ∈ ext ∧ R (x u) (tail x) from split_zero_iff _ _ _ L ext _ tail x]
    constructor
    · rintro ⟨other,h⟩ j
      by_cases e : j = r
      · subst j; exact ((net r).splitRow_iff i x).mp h
      · exact other j e
    · exact fun h => ⟨fun j _ => h j,((net r).splitRow_iff i x).mpr (h r)⟩

/-- Extract the prime, idempotence of its sum operation, and the label
at any specified incidence of a linked connected critical network. -/
theorem critical_prime_incidence [Fintype A] (H : RectangularIncidences net D w)
    (cc : CycleConsistent net D) (linked : InstanceLinked net D) (conn : ConnectedIncidences H)
    (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (critical : ∀ r, ∃ z ∈ relationCover (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D),
      z ∉ (net r).typedRows D) (r : J) (i : Fin (net r).arity) :
    let θ := rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total cc.1 r i) (H.rect r i)
    IrreducibleCongruence θ ∧ ∃ p, p.Prime ∧ Idempotent (sumOp (K := ZMod p) (m+2)) ∧
      Nonempty (PrimeBridgeLabel θ p) := by
  rw [← incidence_canonical H cc.1 cl r i]
  exact perfect_of_internal_bridges H conn (internal_of_critical H cc.1 cl conn critical) cc linked hw ⟨i,rfl⟩

end ZhukCSP.Simplified
