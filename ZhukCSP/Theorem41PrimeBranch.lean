import ZhukCSP.PrimeOccurrenceRelaxation
import ZhukCSP.CentralBoxes

namespace ZhukCSP.Simplified

/-- The prime-label argument of 41(2) relative to an arbitrary closed
parent box. The parent solution and the child solution of the weakening
may be different. The label coordinate itself is unrestricted. -/
theorem relative_zero_lift [Fintype I] {A : I → Type} {u : Op X (m+2)} {O : Set X} [Fact p.Prime]
    (L : LabelledRelaxation u O p) (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    {v : ∀ i, Op (A i) (m+2)} {f : ∀ i, X → A i} (hom : ∀ i, AlgHom (singleAlg u) (singleAlg (v i)) (f i))
    {B : ∀ i, Set (A i)} (cl : ∀ i, IsSubuniverse (singleAlg (v i)) (B i))
    {U : ∀ i, Set (B i)} (abs : ∀ i, Absorbing (singleAlg (subOp (cl i))) (U i) Set.univ)
    (old : ∃ x ∈ O, ∀ i, f i x ∈ B i)
    (weak : ∃ x z, L.rel x z ∧ ∀ i, ∃ h : f i x ∈ B i, (⟨f i x,h⟩ : B i) ∈ U i) :
    ∃ x ∈ O, ∀ i, ∃ h : f i x ∈ B i, (⟨f i x,h⟩ : B i) ∈ U i := by
  let P := {y : L.Carrier | ∀ i, f i y.val.1 ∈ B i}
  have cP : IsSubuniverse L.algebra P := by
    intro s y hy i
    have e := hom i s (fun j => (y j).val.1)
    exact e.symm ▸ cl i s _ (fun j => hy j i)
  let M : Alg (oneOpSig (m+2)) P := ⟨fun s y => ⟨L.algebra.op s (fun j => (y j).val),cP s _ (fun j => (y j).property)⟩⟩
  let g (i) (y : P) : B i := ⟨f i y.val.val.1,y.property i⟩
  have hh (i) : AlgHom M (singleAlg (subOp (cl i))) (g i) := fun s x => Subtype.ext (hom i s _)
  obtain ⟨x,hx,hb⟩ := old
  obtain ⟨y,z,hy,hu⟩ := weak
  obtain ⟨a,zero,good⟩ := prime_zero_lifts_absorbing_box p m hi (M := M) hh abs
    (label := fun a => a.val.val.2) (fun _ _ => rfl)
    ⟨⟨⟨(x,0),(L.zero _).mpr hx⟩,hb⟩,rfl⟩ ⟨⟨⟨(y,z),hy⟩,fun i => (hu i).choose⟩,fun i => (hu i).choose_spec⟩
  exact ⟨a.val.val.1,(L.zero _).mp (zero ▸ a.val.property),fun i => ⟨a.property i,good i⟩⟩

/-- Apply the argument to a specific row of a CSP. Crucial weakening
semantics supplies the child solution of the star weakening. -/
theorem safe_at_prime_incidence [Fintype V] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} (tables : ∀ r, (net r).CompatibleOn D w) (one : OneConsistent net D)
    (r : J) (i : Fin (net r).arity) (rect : RectangularAt ((net r).splitRow D i))
    (irr : IrreducibleCongruence (rectangularCongruence ((net r).compatible_splitRow i (tables r))
      (splitRow_left_total one r i) rect))
    (label : PrimeBridgeLabel (rectangularCongruence ((net r).compatible_splitRow i (tables r))
      (splitRow_left_total one r i) rect) p) [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    {B : ∀ v, Set (DomainAt D v)} (cl : ∀ v, IsSubuniverse (singleAlg (w v)) (B v))
    {U : ∀ v, Set (B v)} (abs : ∀ v, Absorbing (singleAlg (subOp (cl v))) (U v) Set.univ)
    (old : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ B v)
    (weaker : HitsAllWeakenings net D w (fun v => Subtype.val '' (Subtype.val '' U v : Set (DomainAt D v))) r i) :
    ∃ x ∈ tableSolutions net D, ∀ v, ∃ h : x v ∈ B v, (⟨x v,h⟩ : B v) ∈ U v := by
  obtain ⟨S,proj⟩ := prime_occurrence tables one r i rect label
  obtain ⟨cl',sub,strict⟩ := rectangular_star_weakening _ _ _ irr
  obtain ⟨y,inside,other,hit⟩ := weaker
  obtain ⟨z,hz⟩ := (proj y).mpr ⟨other,hit _ cl' sub strict⟩
  apply relative_zero_lift S hi (f := fun v (x : DomainAssignment D) => x v) (fun _ _ _ => rfl) cl abs old
  refine ⟨y,z,hz,fun v => ?_⟩
  obtain ⟨b,⟨a,ha,ea⟩,eb⟩ := inside v
  have eqn : a.val = y v := ea.trans (Subtype.ext eb)
  exact eqn ▸ (show ∃ h : a.val ∈ B v, (⟨a.val,h⟩ : B v) ∈ U v from ⟨a.property,ha⟩)

end ZhukCSP.Simplified
