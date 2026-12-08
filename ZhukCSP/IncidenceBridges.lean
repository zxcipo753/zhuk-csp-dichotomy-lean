import ZhukCSP.LinkedBridges
import ZhukCSP.ConstraintBridges

namespace ZhukCSP

variable {net : J → Table V A} {D : Domains V A} {M : ∀ v, Alg S (DomainAt D v)}

/-- A path of constraints joined at adjacent congruences determines a walk
and a bridge covering its connected pairs. -/
def BridgeRoute (net : J → Table V A) {D : Domains V A} {M : ∀ v, Alg S (DomainAt D v)}
    {u v : V} (θ : Congruence (M u)) (φ : Congruence (M v)) :=
  ∃ (p : Walk net u v) (F : Bridge θ φ), Tracks F p

theorem BridgeRoute.adjacent {v : V} {θ φ : Congruence (M v)} (F : Bridge θ φ)
    (refl : ∀ c, F.rel (c,c) (c,c)) : BridgeRoute net θ φ := by
  refine ⟨.nil _,F,fun a b h => ?_⟩
  have e : a = b := Subtype.ext h.1
  subst b; exact refl a

theorem BridgeRoute.row {r : J} {i j : Fin (net r).arity}
    {θ : Congruence (M ((net r).scope i))} {φ : Congruence (M ((net r).scope j))}
    (F : Bridge θ φ) (h : ∀ t (ht : (net r).Valid D t),
      F.rel (⟨t i,ht.2.1 i⟩,⟨t i,ht.2.1 i⟩) (⟨t j,ht.2.1 j⟩,⟨t j,ht.2.1 j⟩)) :
    BridgeRoute net θ φ := by
  refine ⟨.step r i j (.nil _),F,?_⟩
  rintro a b ⟨t,ht,h0,h1⟩
  have e : (⟨t i,ht.2.1 i⟩ : DomainAt D _) = a := Subtype.ext h0.1.symm
  have g : (⟨t j,ht.2.1 j⟩ : DomainAt D _) = b := Subtype.ext h1
  exact e ▸ g ▸ h t ht

theorem BridgeRoute.trans {u v z : V} {θ : Congruence (M u)} {φ : Congruence (M v)}
    {ψ : Congruence (M z)} (irr : IrreducibleCongruence φ) (h : BridgeRoute net θ φ)
    (g : BridgeRoute net φ ψ) : BridgeRoute net θ ψ := by
  obtain ⟨p,F,hp⟩ := h; obtain ⟨q,G,hq⟩ := g
  exact ⟨p.append q,F.comp G irr,tracks_append irr hp hq⟩

/-- Cycle consistency makes the endpoint bridge reflexive whenever the two
incidence congruences lie over the same variable. -/
theorem BridgeRoute.reflexive {v : V} {θ φ : Congruence (M v)} (h : BridgeRoute net θ φ)
    (cc : CycleConsistent net D) : ∃ F : Bridge θ φ, ∀ a, F.rel (a,a) (a,a) := by
  obtain ⟨p,F,hF⟩ := h
  exact ⟨F,fun a => hF a a (cc.2 v a.val a.property p)⟩

/-- Fix an anchor congruence at each variable. A connecting route to each
incidence and the binary projections of the actual constraints now suffice
to obtain a bridge tracking every row between the anchors. -/
theorem anchor_row_bridges {θ : ∀ v, Congruence (M v)}
    (inc : ∀ r i, Congruence (M ((net r).scope i))) (irr : ∀ r i, IrreducibleCongruence (inc r i))
    (cc : CycleConsistent net D) (routes : ∀ r i, BridgeRoute net (θ ((net r).scope i)) (inc r i))
    (internal : ∀ r i j, ∃ F : Bridge (inc r i) (inc r j), ∀ t (h : (net r).Valid D t),
      F.rel (⟨t i,h.2.1 i⟩,⟨t i,h.2.1 i⟩) (⟨t j,h.2.1 j⟩,⟨t j,h.2.1 j⟩)) :
    HasRowBridges net D θ := by
  intro r i j
  obtain ⟨F,hF⟩ := (routes r i).reflexive cc
  obtain ⟨H,hH⟩ := (routes r j).reflexive cc
  obtain ⟨G,hG⟩ := internal r i j
  let T := F.comp G (irr r i)
  refine ⟨T.comp H.flip (irr r j),fun t ht => ?_⟩
  let a : DomainAt D ((net r).scope i) := ⟨t i,ht.2.1 i⟩
  let b : DomainAt D ((net r).scope j) := ⟨t j,ht.2.1 j⟩
  exact (T.comp_diagonal H.flip _ _ _).mpr ⟨b,(F.comp_diagonal G _ _ _).mpr
    ⟨a,hF a,hG t ht⟩,hH b⟩

end ZhukCSP
