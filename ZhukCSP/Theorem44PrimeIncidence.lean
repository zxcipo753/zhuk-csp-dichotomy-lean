import ZhukCSP.PrimeOccurrenceRelaxation
import ZhukCSP.ParameterFibres

namespace ZhukCSP.Simplified

/-- A tuple in the compatible cover of a table satisfies each strict
weakening written with one coordinate split off. -/
theorem cover_implies_split {q : Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) k}
    (i : Fin q.arity) {z : q.Local D}
    (all : z ∈ relationCover (singleAlg (piOp fun l => w (q.scope l))) (q.typedRows D))
    {Q : DomainAt D (q.scope i) → q.Tail D i → Prop}
    (cl : Compatible (singleAlg (w (q.scope i))) (singleAlg (piOp fun l : {j // j ≠ i} => w (q.scope l.val))) Q)
    (le : ∀ x t, q.splitRow D i x t → Q x t) (proper : ∃ x t, Q x t ∧ ¬ q.splitRow D i x t) :
    Q (z i) (fun l => z l.val) := by
  let P : Set (q.Local D) := {a | Q (a i) (fun l => a l.val)}
  have sub : q.typedRows D ⊆ P := fun a ha => le _ _ ((q.split_local i a).mpr ha)
  obtain ⟨a,t,h,miss⟩ := proper
  let y := q.fill i a t
  have hy : y i = a := by simp [y,Table.fill]
  have ht : (fun l : {j // j ≠ i} => y l.val) = t := by funext l; simp [y,Table.fill,l.property]
  have py : y ∈ P := by change Q (y i) _; rwa [hy,ht]
  exact all P (fun s x hx => cl s _ _ hx)
    (Set.ssubset_iff_exists.mpr ⟨sub,y,py,fun e => miss e⟩)

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

/-- Theorem 44 after a single perfect linear incidence has been found.
Condition (7) is used on the actual all-weaker table, hence the proof
derives surjectivity of the labelled relaxation onto the parameter group. -/
theorem parameter_set_at_prime [AddCommGroup G] {qop : Op Q (m+2)}
    (read : DomainAssignment D → Q) (φ : G → Q) (hg : Idempotent (sumOp (K := G) (m+2)))
    (hr : AlgHom (singleAlg (piOp w)) (singleAlg qop) read)
    (hφ : AlgHom (singleAlg (sumOp (m+2))) (singleAlg qop) φ)
    (cl : ∀ r, (net r).CompatibleOn D w) (one : OneConsistent net D)
    (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (irr : IrreducibleCongruence (rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total one r i) rect))
    (label : PrimeBridgeLabel (rectangularCongruence ((net r).compatible_splitRow i (cl r)) (splitRow_left_total one r i) rect) p)
    [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (weaken : ∀ g, ∃ x : DomainAssignment D, read x = φ g ∧ (∀ s, s ≠ r → (net s).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    let B := {g | ∃ x ∈ tableSolutions net D, read x = φ g}
    B = ∅ ∨ B = Set.univ ∨ ∃ (l : G →+ ZMod p) (c : ZMod p), Function.Surjective l ∧ B = {g | l g = c} := by
  obtain ⟨S,proj⟩ := prime_occurrence cl one r i rect label
  obtain ⟨cw,sub,strict⟩ := rectangular_star_weakening _ _ _ irr
  apply S.fibre_parameters hi hg read φ hr hφ
  intro g
  obtain ⟨x,eqn,others,all⟩ := weaken g
  have full := ((net r).mem_onScope _ ((net r).view x)).mp all
  obtain ⟨z,hz⟩ := (proj x).mpr ⟨others,cover_implies_split i full cw sub strict⟩
  exact ⟨x,z,hz,eqn⟩

/-- The linked connected critical case, with no label, bridge, or
surjectivity of the original solution set assumed. -/
theorem parameter_set_of_connected_critical [AddCommGroup G] {qop : Op Q (m+2)}
    (read : DomainAssignment D → Q) (φ : G → Q) (hg : Idempotent (sumOp (K := G) (m+2)))
    (hr : AlgHom (singleAlg (piOp w)) (singleAlg qop) read)
    (hφ : AlgHom (singleAlg (sumOp (m+2))) (singleAlg qop) φ)
    (H : RectangularIncidences net D w) (cc : CycleConsistent net D) (linked : InstanceLinked net D)
    (conn : ConnectedIncidences H) (cl : ∀ r, (net r).CompatibleOn D w) (hw : ∀ v, SpecialWNU (w v))
    (critical : ∀ r, ∃ z ∈ relationCover (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D),
      z ∉ (net r).typedRows D) (r : J) (i : Fin (net r).arity)
    (weaken : ∀ g, ∃ x : DomainAssignment D, read x = φ g ∧ (∀ s, s ≠ r → (net s).Satisfied x.values) ∧
      ((net r).cover w).Satisfied x.values) :
    let B := {g | ∃ x ∈ tableSolutions net D, read x = φ g}
    B = ∅ ∨ B = Set.univ ∨ ∃ p, p.Prime ∧ ∃ (l : G →+ ZMod p) (c : ZMod p), Function.Surjective l ∧ B = {g | l g = c} := by
  obtain ⟨irr,p,hp,hi,⟨label⟩⟩ := critical_prime_incidence H cc linked conn cl hw critical r i
  let _ : Fact p.Prime := ⟨hp⟩
  exact (parameter_set_at_prime read φ hg hr hφ cl cc.1 r i (H.rect r i) irr label hi weaken).imp_right
    (fun h => h.imp_right (fun cert => ⟨p,hp,cert⟩))

end ZhukCSP.Simplified
