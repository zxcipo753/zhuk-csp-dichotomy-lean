import ZhukCSP.LabelledRestriction

namespace ZhukCSP

def tableSolutions (net : J → Table V A) (D : Domains V A) : Set (DomainAssignment D) :=
  {x | ∀ j, (net j).Satisfied x.values}

/-- Adjoining a prime label at a single occurrence in an actual table.
Projection onto assignments gives the star weakening, and the zero slice
recovers every original constraint, including shared and repeated variables. -/
theorem linked_network_label [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (hw : ∀ v, SpecialWNU (w v))
    (tables : ∀ r, (net r).CompatibleOn D w) (cc : CycleConsistent net D)
    (linked : InstanceLinked net D) (θ : ∀ v, Congruence (singleAlg (w v)))
    (irr : ∀ v, IrreducibleCongruence (θ v)) (bridges : HasRowBridges net D θ)
    (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (anchor : θ ((net r).scope i) = rectangularCongruence ((net r).compatible_splitRow i (tables r))
      (splitRow_left_total cc.1 r i) rect) :
    ∃ p, p.Prime ∧ Idempotent (sumOp (K := ZMod p) (m+2)) ∧
      ∃ L : LabelledRelaxation (piOp w) (tableSolutions net D) p, ∀ x : DomainAssignment D,
        (∃ z, L.rel x z) ↔ (∀ j, j ≠ r → (net j).Satisfied x.values) ∧
          ∃ a, congruenceStar (θ ((net r).scope i)) (x ((net r).scope i)) a ∧
            (net r).splitRow D i a ((net r).tailOf i x) := by
  classical
  let v := (net r).scope i
  let R := (net r).splitRow D i
  let cl := (net r).compatible_splitRow i (tables r)
  let sd := splitRow_left_total cc.1 r i
  let ψ := rectangularCongruence cl sd rect
  have e : θ v = ψ := anchor
  obtain ⟨F,hF⟩ := full_bridge_of_linked irr bridges cc linked (v := v) ⟨r,i,rfl⟩
  have self : ∃ G : Bridge ψ ψ, ∀ a b, G.rel (a,a) (b,b) :=
    e ▸ (show ∃ G : Bridge (θ v) (θ v), ∀ a b, G.rel (a,a) (b,b) from ⟨F,hF⟩)
  obtain ⟨G,hG⟩ := self
  have hψ : IrreducibleCongruence ψ := e ▸ irr v
  obtain ⟨p,hp,hi,row,_,proj⟩ := labelled_rectangular_weakening (hw v) cl sd rect hψ G hG
  let ext := {x : DomainAssignment D | ∀ j, j ≠ r → (net j).Satisfied x.values}
  let read (x : DomainAssignment D) := (x v,(net r).tailOf i x)
  let S := row.on_occurrence ext (table_external_closed tables r) read (fun _ _ => rfl)
  have zero (x : DomainAssignment D) : S.rel x 0 ↔ x ∈ tableSolutions net D := by
    rw [S.zero]
    constructor
    · rintro ⟨hout,hrow⟩ j
      by_cases h : j = r
      · subst j; exact ((net r).splitRow_iff i x).mp hrow
      · exact hout j h
    · exact fun h => ⟨fun j _ => h j,((net r).splitRow_iff i x).mpr (h r)⟩
  refine ⟨p,hp,hi,⟨S.rel,S.closed,zero⟩,fun x => ?_⟩
  change (∃ z, x ∈ ext ∧ row.rel (read x) z) ↔ x ∈ ext ∧ _
  rw [show θ ((net r).scope i) = ψ from e]
  constructor
  · rintro ⟨z,h,t⟩; exact ⟨h,(proj _).mp ⟨z,t⟩⟩
  · rintro ⟨h,t⟩; obtain ⟨z,hz⟩ := (proj (read x)).mpr t; exact ⟨z,h,hz⟩

/-- Exact equivalence between typed solutions and restriction of the original
CSP domains to the fibres of a family of quotient maps. -/
theorem pc_network_restriction {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} [Fact p.Prime]
    (L : LabelledRelaxation (piOp w) (tableSolutions net D) p)
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) (atVar : I → V) {v : ∀ i, Op (B i) (m+2)}
    (hw : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i)) (bf : ∀ i, BinaryFree (singleAlg (v i)))
    (pc : ∀ i, PolynomiallyComplete (singleAlg (v i))) (f : ∀ i, DomainAt D (atVar i) → B i)
    (hh : ∀ i, AlgHom (singleAlg (w (atVar i))) (singleAlg (v i)) (f i))
    (cover : ∀ i b, ∃ x z, L.rel x z ∧ f i (x (atVar i)) = b)
    {y z} (weak : L.rel y z) :
    (∃ x ∈ tableSolutions net D, ∀ i, f i (x (atVar i)) = f i (y (atVar i))) ↔
      ∃ s, NetworkSolution net D s := by
  constructor
  · rintro ⟨x,h,_⟩; exact ⟨x.values,fun v => (x v).property,h⟩
  · rintro ⟨s,hs⟩
    let old : DomainAssignment D := fun v => ⟨s v,hs.1 v⟩
    exact L.restrict_pc hi hw cf bf pc (f := fun i x => f i (x (atVar i)))
      (fun i s x => hh i s _) cover ⟨old,hs.2⟩ weak

end ZhukCSP
