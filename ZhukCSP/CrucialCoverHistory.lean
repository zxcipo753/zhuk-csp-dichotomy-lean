import ZhukCSP.SharedCoverVariables
import ZhukCSP.CoverFriendship

namespace ZhukCSP

/-- Cruciality prevents fragmentation even in a network with isolated
variables. Witnesses for one row on each side can be spliced along a cut. -/
theorem CrucialIn.not_fragmented {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cr : CrucialIn net D E w) : ¬ Fragmented net := by
  classical
  rintro ⟨U,⟨_,hu,r,i,rfl⟩,⟨_,hv,k,j,rfl⟩,cut⟩
  obtain ⟨x,hx,restX,_,_⟩ := cr.2 r
  obtain ⟨y,hy,restY,_,_⟩ := cr.2 k
  let z (v : V) := if v ∈ U then y.values v else x.values v
  refine cr.1 ⟨z,fun v => ?_,fun s => ?_⟩
  · by_cases e : v ∈ U
    · simpa [z,e,DomainAssignment.values] using hy v
    · simpa [z,e,DomainAssignment.values] using hx v
  · rcases cut s with left | right
    · have ne : s ≠ k := by rintro rfl; exact hv (left j)
      have eqn : z ∘ (net s).scope = y.values ∘ (net s).scope := funext (fun l => ite_eq_left (left l))
      exact (congrArg (fun t => t ∈ (net s).rows) eqn).mpr (restY s ne)
    · have ne : s ≠ r := by rintro rfl; exact right i hu
      have eqn : z ∘ (net s).scope = x.values ∘ (net s).scope := funext (fun l => ite_eq_right (right l))
      exact (congrArg (fun t => t ∈ (net s).rows) eqn).mpr (restX s ne)

def ScopeNeighbors (net : J → Table V A) (v u : V) := v = u ∨ ∃ r i j, (net r).scope i = v ∧ (net r).scope j = u

/-- In an actual expanded cover every new friendship descends to a
friendship of the parents. Diagonal constraints have just one parent. -/
theorem ExpandedCover.parents_neighbors {net : J → Table V A} {D : Domains V A}
    {child : K → Table W A} {G : Domains W A} (F : ExpandedCover net D child G)
    {u v} (edge : ScopeNeighbors child u v) : ScopeNeighbors net (F.parent u) (F.parent v) := by
  rcases edge with rfl | ⟨k,i,j,rfl,rfl⟩
  · exact Or.inl rfl
  · cases F.row k with
    | weak r c sc _ _ => exact Or.inr ⟨r,c i,c j,(sc i).symm,(sc j).symm⟩
    | diagonal v sc _ => exact Or.inl ((sc i).trans (sc j).symm)

/-- Network specialization of the 8.29 contradiction in 9.6. The
occurrence graphs are connected by cruciality. The remaining inputs
are the bounded genealogy, occurrence tags and preserved tags at a step. -/
theorem finite_crucial_cover_history {X A : Type} (H : CoverHistory X) (K : Nat) (cap : ∀ x, H.depth x ≤ K)
    {V J : Nat → Type} (net : ∀ t, J t → Table (V t) A) (D E : ∀ t, Domains (V t) A)
    (w : ∀ t v, Op (DomainAt (D t) v) m) (cr : ∀ t, CrucialIn (net t) (D t) (E t) (w t))
    (tag : ∀ t, V t → X)
    (edges : ∀ t u v, ScopeNeighbors (net t) u v → H.friend (tag t u) (tag t v))
    (shared : ∀ t, ∃ u v, Occurs (net t) u ∧ Occurs (net (t+1)) v ∧ tag t u = tag (t+1) v)
    (all : ∀ x, ∃ t v, Occurs (net t) v ∧ tag t v = x) : Finite X :=
  finite_connected_cover_history H K cap net tag (fun t => (cr t).not_fragmented)
    (fun t r i j => edges t _ _ (Or.inr ⟨r,i,j,rfl,rfl⟩)) shared all

end ZhukCSP
