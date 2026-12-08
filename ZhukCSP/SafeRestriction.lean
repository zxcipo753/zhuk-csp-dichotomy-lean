import ZhukCSP.SelfBridgeLabel
import ZhukCSP.IncidenceBridges
import ZhukCSP.SplitTables

namespace ZhukCSP

/-- The reduced assignment supplied by replacing this constraint with all
strictly weaker compatible relations on its scope. This is the witness
in the definition of a crucial constraint. -/
def HitsAllWeakenings (net : J → Table V A) (D : Domains V A) (w : ∀ v, Op (DomainAt D v) m)
    (C : V → Set A) (r : J) (i : Fin (net r).arity) :=
  ∃ x : DomainAssignment D, (∀ v, (x v).val ∈ C v) ∧ (∀ j, j ≠ r → (net j).Satisfied x.values) ∧
    ∀ Q : DomainAt D ((net r).scope i) → (net r).Tail D i → Prop,
      Compatible (singleAlg (w ((net r).scope i)))
        (singleAlg (piOp (fun k : {j // j ≠ i} => w ((net r).scope k.val)))) Q →
      (∀ a b, (net r).splitRow D i a b → Q a b) →
      (∃ a b, Q a b ∧ ¬ (net r).splitRow D i a b) → Q (x ((net r).scope i)) ((net r).tailOf i x)

/-- Linked rectangular branch of 9.7 for a finite network of actual CSP tables.
A weakened instance hits the box; the old solution is unrestricted. The
bounds on the operations express the binary-absorbing/central alternatives
independently on each actual domain. -/
theorem safeRestriction_linked_rectangular [Fintype V] [Fintype A]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (tables : ∀ r, (net r).CompatibleOn D w)
    (cc : CycleConsistent net D) (linked : InstanceLinked net D)
    (θ : ∀ v, Congruence (singleAlg (w v))) (irr : ∀ v, IrreducibleCongruence (θ v))
    (bridges : HasRowBridges net D θ) (C : V → Set A)
    (nonlinear : ∀ v, let U : Set (DomainAt D v) := {a | a.val ∈ C v}
      BinaryAbsorbs (singleAlg (w v)) U ∨ IsCentral (w v) U)
    (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (anchor : θ ((net r).scope i) = rectangularCongruence ((net r).compatible_splitRow i (tables r))
      (splitRow_left_total cc.1 r i) rect) (weaker : HitsAllWeakenings net D w C r i) :
    (∃ x, NetworkSolution net (restrictDomains D C) x) ↔ ∃ x, NetworkSolution net D x := by
  classical
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,((restrict_solution_iff C x).mp h).1⟩
  rintro ⟨old,hold⟩
  let u := (net r).scope i
  let R := (net r).splitRow D i
  let cl := (net r).compatible_splitRow i (tables r)
  let onto := splitRow_left_total cc.1 r i
  let ψ := rectangularCongruence cl onto rect
  have eu : θ u = ψ := anchor
  have hψ : IrreducibleCongruence ψ := eu ▸ irr u
  obtain ⟨F,diag⟩ := full_bridge_of_linked irr bridges cc linked (v := u) ⟨r,i,rfl⟩
  have both : ∃ G : Bridge ψ ψ, ∀ a b, G.rel (a,a) (b,b) := eu ▸ (show ∃ G : Bridge (θ u) (θ u), ∀ a b, G.rel (a,a) (b,b) from ⟨F,diag⟩)
  obtain ⟨G,hG⟩ := both
  obtain ⟨p,hp,idem,⟨L⟩⟩ := prime_label_of_self_bridge (hw u) hψ G hG
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨cl',sub,strict⟩ := rectangular_star_weakening cl onto rect hψ
  obtain ⟨x,hC,hout,hweak⟩ := weaker
  let external := {x : DomainAssignment D | ∀ j, j ≠ r → (net j).Satisfied x.values}
  let split := (net r).tailOf (D := D) i
  let a : DomainAssignment D := fun v => ⟨old v,hold.1 v⟩
  have original : ∃ x ∈ external, R (x u) (split x) :=
    ⟨a,fun j _ => hold.2 j,((net r).splitRow_iff i a).mpr (hold.2 r)⟩
  obtain ⟨z,hz,hr,inside⟩ := safe_restriction_prime_bridge p m idem cl onto rect L
    (table_external_closed tables r) (first := fun x : DomainAssignment D => x u) (tail := split)
    (fun _ _ => rfl) (fun _ _ => rfl) (f := fun v (x : DomainAssignment D) => x v)
    (fun _ _ _ => rfl) (fun v => absorbing_of_binary_or_central (nonlinear v))
    original ⟨x,hout,hweak _ cl' sub strict,hC⟩
  refine ⟨DomainAssignment.values z,(restrict_solution_iff _ _).mpr ⟨⟨fun v => (z v).property,?_⟩,inside⟩⟩
  intro j; by_cases eqn : j = r
  · subst j; exact ((net r).splitRow_iff i z).mp hr
  · exact hz j eqn

/-- For a nonfragmented nonlinked irreducible instance, irreducibility itself
supplies the simultaneous binary-absorption case on the original domains. -/
theorem safeRestriction_nonlinked_binary [Fintype V] [Fintype J] {net : J → Table V A}
    {D : Domains V A} (hi : Irreducible net D) (nf : ¬ Fragmented net) (nl : ¬ InstanceLinked net D)
    (M : V → Alg S A) (C : V → Set A) (t : Term S (Fin 2))
    (dom : ∀ v, IsSubuniverse (M v) {a | (v,a) ∈ D})
    (tables : ∀ r s (y : Fin (S.ar s) → Tuple A (net r).arity), (∀ j, y j ∈ (net r).rows) →
      (fun i => (M ((net r).scope i)).op s (fun j => y j i)) ∈ (net r).rows)
    (ht : ∀ v, AbsorbsWith (M v) t (C v) {a | (v,a) ∈ D})
    (ne : ∀ v, ∃ a ∈ C v, (v,a) ∈ D) :
    (∃ s, NetworkSolution net (restrictDomains D C) s) ↔ ∃ s, NetworkSolution net D s :=
  safe_binary_subdirect M C t dom tables ht ne
    (((hi V J net D (projected_refl net D)).resolve_left nf).resolve_left nl)

end ZhukCSP
