import ZhukCSP.PolyComplexity
import ZhukCSP.PolyCrucialCoverage

namespace ZhukCSP.PolyWeakening

open Search

def validRows (q : Table (Fin n) (Fin d)) (D : State n d) := q.rows.filter (q.Valid D)

theorem mem_validRows (q : Table (Fin n) (Fin d)) (D : State n d) (t) :
    t ∈ validRows q D ↔ q.Valid D t := by
  unfold validRows
  exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨h.1,h⟩⟩

/-- At one-consistency every domain value already occurs in every incident
column of a normalized row. Enlarging a row inside the domain box therefore
preserves its unary projections. -/
theorem same_projections {qs : Input n d} {D : State n d} (one : OneConsistent (listNetwork qs) D)
    (r : Fin qs.length) (i : Fin (qs.get r).arity) :
    (validRows (qs.get r) D).image (fun t => t i) = fibre D ((qs.get r).scope i) := by
  ext a; constructor
  · intro h
    obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem_validRows ..).mp mem).2.1 i⟩
  · intro h
    obtain ⟨t,ht,e⟩ := one _ (Finset.mem_filter.mp h).2 r i rfl
    exact Finset.mem_image.mpr ⟨t,(mem_validRows ..).mpr ht,e⟩

theorem alternative_rank {qs : Input n d} {D : State n d} {w : Op (Fin d) m}
    (one : OneConsistent (listNetwork qs) D) (r : Fin qs.length) (arity : (qs.get r).arity ≤ k)
    {U} (mem : U ∈ supersets w D (qs.get r)) :
    rank d k U < rank d k (validRows (qs.get r) D) := by
  let q := qs.get r
  have spec := (all_supersets ..).mp mem
  have sub : validRows q D ⊆ U := fun t ht => spec.2.1 t ((mem_validRows ..).mp ht)
  obtain ⟨t,ht,bad⟩ := spec.2.2.1
  apply strict_relaxation arity (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => bad ((mem_validRows ..).mp (e.ge ht)).1⟩)
  apply Finset.sum_congr rfl; intro i _
  apply congrArg Finset.card
  apply Finset.Subset.antisymm (Finset.image_subset_image sub)
  intro a ha; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  rw [same_projections one r i]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(spec.1 x hx).1 i⟩

theorem pin_rank {q : Table (Fin n) (Fin d)} {D E : State n d} (sub : E ⊆ D) (k : Nat) :
    rank d k (validRows q E) ≤ rank d k (validRows q D) := by
  let mask (i : Fin q.arity) (a : Fin d) := decide ((q.scope i,a) ∈ E)
  have e : validRows q E = (validRows q D).filter (fun t => ∀ i, mask i (t i) = true) := by
    ext t; rw [mem_validRows,Finset.mem_filter,mem_validRows]
    exact ⟨fun h => ⟨⟨h.1,fun i => sub (h.2.1 i),h.2.2⟩,fun i => decide_eq_true (h.2.1 i)⟩,
      fun h => ⟨h.1.1,fun i => of_decide_eq_true (h.2 i),h.1.2.2⟩⟩
  rw [e]; exact restrict_rank .. 

def maximumRank (k : Nat) (qs : Input n d) (D : State n d) :=
  Finset.univ.sup (fun r : Fin qs.length => rank d k (validRows (qs.get r) D))

/-- Every row of a simultaneously weakened child, even after its unary
pin, lies below the parent's maximum rank. Empty children have rank zero. -/
theorem weaker_maximum {qs : Input n d} {D E : State n d} (sub : E ⊆ D) (w : Op (Fin d) m)
    (one : OneConsistent (listNetwork qs) D) (arity : ∀ q ∈ qs, q.arity ≤ k)
    (live : (every w D qs) ≠ []) :
    maximumRank k (every w D qs) E < maximumRank k qs D := by
  let Q := every w D qs
  have hit : Nonempty (Fin Q.length) := by
    have len : 0 < Q.length := List.length_pos_of_ne_nil live
    exact ⟨⟨0,len⟩⟩
  let _ := hit
  obtain ⟨j,_,eqMax⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α := Fin Q.length))
    (fun r : Fin Q.length => rank d k (validRows (Q.get r) E))
  change Finset.univ.sup _ < _
  rw [eqMax]
  obtain ⟨q,hq,orig⟩ := List.mem_flatMap.mp (Q.get_mem j)
  obtain ⟨r,rfl⟩ := List.mem_iff_get.mp hq
  obtain ⟨U,hU,eqn⟩ := List.mem_map.mp orig
  rw [← eqn]
  have mem : U ∈ supersets w D (qs.get r) := by simpa [ordered] using hU
  have valid : validRows (withRows (qs.get r) U) D = U := by
    ext t; rw [mem_validRows]; exact ⟨And.left,fun h => ⟨h,((all_supersets ..).mp mem).1 t h⟩⟩
  apply (pin_rank sub k).trans_lt
  rw [valid]
  exact (alternative_rank one r (arity _ (qs.get_mem r)) mem).trans_le
    (Finset.le_sup (f := fun i : Fin qs.length => rank d k (validRows (qs.get i) D)) (Finset.mem_univ r))

end ZhukCSP.PolyWeakening
