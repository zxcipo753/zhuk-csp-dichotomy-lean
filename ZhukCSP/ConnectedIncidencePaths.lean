import ZhukCSP.IncidenceComponents
import ZhukCSP.IncidenceBridges
import ZhukCSP.DividingCongruences

namespace ZhukCSP.Simplified

variable {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (H : RectangularIncidences net D w)

/-- Connectivity of the graph of rectangular constraints in §3.1, including
irreducibility of every incidence congruence actually used. -/
def ConnectedIncidences := (∀ r v, (net r).mentions v → IrreducibleCongruence (H.con r v)) ∧
  ∀ r s, s ∈ incidenceComponent H r

/-- The within-constraint consequence of Lemma 33 needed for Lemma 34.
A critical row with essential endpoints supplies the required corner. -/
def InternalBridges := ∀ r i j, ∃ F : Bridge (H.con r ((net r).scope i)) (H.con r ((net r).scope j)),
  ∀ t (h : (net r).Valid D t), F.rel (⟨t i,h.2.1 i⟩,⟨t i,h.2.1 i⟩) (⟨t j,h.2.1 j⟩,⟨t j,h.2.1 j⟩)

theorem incidence_route (conn : ConnectedIncidences H) (rows : InternalBridges H)
    {r s : J} {u v : V} (left : (net r).mentions u) (right : (net s).mentions v) :
    BridgeRoute net (D := D) (M := fun j => singleAlg (w j)) (H.con r u) (H.con s v) := by
  have within (k : J) {a b} (oa : (net k).mentions a) (ob : (net k).mentions b) :
      BridgeRoute net (D := D) (M := fun j => singleAlg (w j)) (H.con k a) (H.con k b) := by
    obtain ⟨i,rfl⟩ := oa; obtain ⟨j,rfl⟩ := ob
    obtain ⟨F,h⟩ := rows k i j; exact BridgeRoute.row F h
  have path : Relation.ReflTransGen (RowAdjacent H) r s := conn.2 r s
  induction path generalizing v with
  | refl => exact within r left right
  | @tail k l _ edge ih =>
    obtain ⟨a,ok,ol,F,hF⟩ := edge
    exact ((ih ok).trans (conn.1 k a ok) (.adjacent F hF)).trans (conn.1 l a ol) (within l ol right)

theorem common_variable_adjacent (conn : ConnectedIncidences H) (rows : InternalBridges H)
    (cc : CycleConsistent net D) {r s v} (hr : (net r).mentions v) (hs : (net s).mentions v) :
    AdjacentCongruences (H.con r v) (H.con s v) := (incidence_route H conn rows hr hs).reflexive cc

theorem incidence_tracks_path (conn : ConnectedIncidences H) (rows : InternalBridges H)
    (cc : CycleConsistent net D) {u v} (p : Walk net u v) {r s} (hr : (net r).mentions u)
    (hs : (net s).mentions v) :
    ∃ F : Bridge (H.con r u) (H.con s v), Tracks (M := fun j => singleAlg (w j)) F p := by
  induction p generalizing s with
  | nil =>
    obtain ⟨F,h⟩ := common_variable_adjacent H conn rows cc hr hs
    refine ⟨F,fun a b e => ?_⟩
    have eqn : a = b := Subtype.ext e.1
    exact eqn ▸ h a
  | step k i j p ih =>
    obtain ⟨F,hF⟩ := ih (s := k) ⟨i,rfl⟩
    obtain ⟨G,hG⟩ := rows k i j
    obtain ⟨K,hK⟩ := common_variable_adjacent H conn rows cc ⟨j,rfl⟩ hs
    let irrI := conn.1 k _ ⟨i,rfl⟩
    let irrJ := conn.1 k _ ⟨j,rfl⟩
    refine ⟨(F.comp G irrI).comp K irrJ,?_⟩
    rintro a b ⟨t,ht,hd,eqn⟩
    let d : DomainAt D ((net k).scope i) := ⟨t i,ht.2.1 i⟩
    have last : (⟨t j,ht.2.1 j⟩ : DomainAt D ((net k).scope j)) = b := Subtype.ext eqn
    exact ((F.comp G irrI).comp_diagonal K irrJ _ _).mpr ⟨b,(F.comp_diagonal G irrI _ _).mpr
      ⟨d,hF a d hd,last ▸ hG t ht⟩,hK b⟩

theorem perfect_of_internal_bridges [Fintype A] (conn : ConnectedIncidences H) (rows : InternalBridges H)
    (cc : CycleConsistent net D) (linked : InstanceLinked net D) (hw : ∀ v, SpecialWNU (w v))
    {r v} (hv : (net r).mentions v) :
    IrreducibleCongruence (H.con r v) ∧ ∃ p, p.Prime ∧ Idempotent (sumOp (K := ZMod p) (m+2)) ∧
      Nonempty (PrimeBridgeLabel (H.con r v) p) := by
  classical
  let := Fintype.ofFinite (DomainAt D v)
  have irr := conn.1 r v hv
  obtain ⟨i,hi⟩ := hv
  obtain ⟨F,diag⟩ := full_diagonal_of_pair_bridges irr (fun a b => by
    obtain ⟨p,hp⟩ := linked v ⟨r,i,hi⟩ a.val b.val a.property b.property
    obtain ⟨G,hG⟩ := incidence_tracks_path H conn rows cc p ⟨i,hi⟩ (⟨i,hi⟩ : (net r).mentions v)
    exact ⟨G,fun d => hG d d (cc.2 v d.val d.property p),hG a b hp⟩)
  obtain ⟨p,hp,hi,label⟩ := prime_label_of_self_bridge (hw v) irr F diag
  exact ⟨irr,p,hp,hi,label⟩

end ZhukCSP.Simplified
