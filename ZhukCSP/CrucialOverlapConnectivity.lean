import ZhukCSP.CrucialCoverAlternative
import ZhukCSP.CoverIrreducibility

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {D : Domains V A} {w : ∀ v, Op (DomainAt D v) n} {net : J → Table V A}

theorem crucial_unfragmented {U : ∀ v, Set (DomainAt D v)}
    (bad : CrucialRows net D w {x | ∀ v, x v ∈ U v}) : ¬ Fragmented net := by
  classical
  rintro ⟨P,⟨_,left,r,i,rfl⟩,⟨_,right,s,j,rfl⟩,split⟩
  obtain ⟨x,bx,rx,_⟩ := bad.2 r
  obtain ⟨y,by',sy,_⟩ := bad.2 s
  let a : DomainAssignment D := fun v => if v ∈ P then y v else x v
  have inside (v) : a v ∈ U v := by
    by_cases h : v ∈ P
    · simpa [a,h] using by' v
    · simpa [a,h] using bx v
  refine bad.1 ⟨a,inside,fun k => ?_⟩
  rcases split k with yes | no
  · have ne : k ≠ s := by rintro rfl; exact right (yes j)
    have eqn : a.values ∘ (net k).scope = y.values ∘ (net k).scope := funext (fun c =>
      congrArg Subtype.val (ite_eq_left (yes c)))
    exact (congrArg (· ∈ (net k).rows) eqn).mpr (sy k ne)
  · have ne : k ≠ r := by rintro rfl; exact no i left
    have eqn : a.values ∘ (net k).scope = x.values ∘ (net k).scope := funext (fun c =>
      congrArg Subtype.val (ite_eq_right (no c)))
    exact (congrArg (· ∈ (net k).rows) eqn).mpr (rx k ne)

theorem crucial_nonempty_scope {U : Set (DomainAssignment D)} (bad : CrucialRows net D w U)
    (r : J) (live : ∃ t, (net r).Valid D t) : Nonempty (Fin (net r).arity) := by
  classical
  by_contra no
  obtain ⟨a,ba,rest,_⟩ := bad.2 r
  obtain ⟨t,h⟩ := live
  exact bad.1 ⟨a,ba,fun k => by
    by_cases e : k=r
    · subst k; exact (congrArg (· ∈ (net r).rows) (show a.values ∘ (net r).scope = t from funext fun i => (no ⟨i⟩).elim)).mpr h.1
    · exact rest k e⟩

omit [Fintype A] in
theorem overlap_connects (H : RectangularIncidences net D w) (nf : ¬ Fragmented net)
    (live : ∀ r, Nonempty (Fin (net r).arity)) (adj : ∀ r s v, (net r).mentions v → (net s).mentions v →
      AdjacentCongruences (H.con r v) (H.con s v)) (r s : J) : s ∈ incidenceComponent H r := by
  obtain ⟨i⟩ := live r; obtain ⟨j⟩ := live s
  obtain ⟨p⟩ := walk_of_not_fragmented nf (show Occurs net ((net r).scope i) from ⟨r,i,rfl⟩)
    (show Occurs net ((net s).scope j) from ⟨s,j,rfl⟩)
  have reach {v} (q : Walk net ((net r).scope i) v) (k) (h : (net k).mentions v) : k ∈ incidenceComponent H r := by
    induction q generalizing k with
    | nil => exact Relation.ReflTransGen.single ⟨_,⟨i,rfl⟩,h,adj r k _ ⟨i,rfl⟩ h⟩
    | step l a b q ih => exact (ih l ⟨a,rfl⟩).tail ⟨_,⟨b,rfl⟩,h,adj l k _ ⟨b,rfl⟩ h⟩
  exact reach p s ⟨j,rfl⟩

omit [Fintype A] in
theorem connects_of_reversed {u v a b} (p : Walk net u v) (h : p.reverse.Connects D b a) : p.Connects D a b := by
  induction p generalizing a b with
  | nil => exact ⟨h.1.symm,h.1 ▸ h.2⟩
  | step r i j p ih =>
    obtain ⟨c,⟨t,vt,atv,atc⟩,old⟩ := (Walk.connects_append ..).mp h
    exact ⟨t,vt,atc.symm ▸ ih old,atv.1.symm⟩

omit [Fintype A] in
/-- Paths from a common dividing congruence give a reflexive bridge at
every shared variable. Cycle consistency applies to the entire joined walk. -/
theorem adjacency_of_anchor_paths {z : V} {σ : Congruence (singleAlg (w z))} (irr : IrreducibleCongruence σ)
    (H : RectangularIncidences net D w) (cc : CycleConsistent net D)
    (routes : ∀ r v, (net r).mentions v → BridgeRoute net (D := D) (M := fun v => singleAlg (w v)) σ (H.con r v))
    (r s : J) (v : V) (hr : (net r).mentions v) (hs : (net s).mentions v) : AdjacentCongruences (H.con r v) (H.con s v) := by
  obtain ⟨p,B,tracks⟩ := routes r v hr
  have back : BridgeRoute net (D := D) (M := fun v => singleAlg (w v)) (H.con r v) σ :=
    ⟨p.reverse,B.flip,fun a b h => tracks b a (connects_of_reversed p h)⟩
  exact (back.trans irr (routes s v hs)).reflexive cc

end ZhukCSP.Simplified
