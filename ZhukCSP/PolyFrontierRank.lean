import ZhukCSP.PolyWeakeningDescent
import ZhukCSP.PolyRegularDomains

namespace ZhukCSP.PolyWeakening

open Search PolyProjection PolyIrreducibility

def ArityBound (k : Nat) (qs : Input n d) := ∀ q ∈ qs, q.arity ≤ k

theorem maximum_le_height {qs : Input n d} (bound : ArityBound k qs) (D : State n d) :
    maximumRank k qs D ≤ PolyComplexity.relationHeight d k :=
  Finset.sup_le fun i _ => PolyComplexity.rank_bound _ (bound _ (qs.get_mem i))

theorem maximum_mono (qs : Input n d) (k) {D E : State n d} (h : E ⊆ D) :
    maximumRank k qs E ≤ maximumRank k qs D := by
  apply Finset.sup_le; intro i _
  exact (pin_rank h k).trans (Finset.le_sup (f := fun r : Fin qs.length => rank d k (validRows (qs.get r) D)) (Finset.mem_univ i))

theorem frontier_arity {qs : Input n d} (bound : ArityBound k qs) (M : Finset (Clause qs)) :
    ArityBound k (network M) := by
  intro q h; obtain ⟨c,_,rfl⟩ := List.mem_map.mp h; exact bound (qs.get c.1) (qs.get_mem c.1)

theorem every_arity {qs : Input n d} (bound : ArityBound k qs) (w : Op (Fin d) m) (D : State n d) :
    ArityBound k (every w D qs) := by
  intro q h; obtain ⟨b,hb,eqn⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp eqn; exact bound b hb

theorem query_arity {qs : Input n d} (bound : ArityBound k qs) (D : State n d) (u) :
    ArityBound k (query qs D u) := by
  intro q h; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  apply LE.le.trans _ (bound r hr)
  change (List.filter _ (List.finRange r.arity)).length ≤ _
  exact (List.length_filter_le ..).trans_eq List.length_finRange

theorem frontier_rank {qs : Input n d} {w : Op (Fin d) m} {D : State n d}
    (one : OneConsistent (listNetwork qs) D) (bound : ArityBound k qs)
    {M : Finset (Clause qs)} (le : M ⊆ pool w D qs) :
    maximumRank k (network M) D ≤ maximumRank k qs D := by
  classical
  apply Finset.sup_le; intro j _
  obtain ⟨c,hc,eqn⟩ := List.mem_map.mp ((network M).get_mem j)
  rw [← eqn]
  have mem := le (Finset.mem_filter.mp ((frontier_mem ..).mp hc)).1
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
  apply LE.le.trans _ (Finset.le_sup (f := fun i : Fin qs.length => rank d k (validRows (qs.get i) D)) (Finset.mem_univ i))
  rcases Finset.mem_insert.mp hU with rfl | relaxed
  · apply le_of_eq; congr 1
    ext t; rw [mem_validRows]; apply Iff.trans _ (mem_validRows _ D _).symm
    exact ⟨fun h => (mem_validRows (qs.get i) D _).mp h.1,fun h => ⟨(mem_validRows (qs.get i) D _).mpr h,h.2⟩⟩
  · have same : validRows (tableOf (⟨i,U⟩ : Clause qs)) D = U := by
      ext t; rw [mem_validRows]
      exact ⟨And.left,fun h => ⟨h,((all_supersets ..).mp relaxed).1 t h⟩⟩
    rw [same]; exact (alternative_rank one i (bound _ (qs.get_mem i)) relaxed).le

end ZhukCSP.PolyWeakening
