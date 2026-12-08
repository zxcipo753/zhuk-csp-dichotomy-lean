import ZhukCSP.PolyIrreducibilityPass
import ZhukCSP.CycleAlgebra

namespace ZhukCSP.PolyIrreducibility

open Search PolyProjection

theorem query_smaller (qs : Input n d) (D : State n d) {u a} (ha : (u,a) ∈ D)
    {k : Nat} (large : 1 < k) (cap : ∀ v, (fibre D v).card ≤ k) (v) :
    (fibre (queryDom (pairs qs D) D u a) v).card < k := by
  let R := pairs qs D
  let F := queryDom R D u a
  have rule b (h : b ∈ fibre F v) :
      if keep R D u v then ((u,a),(v,b)) ∈ R else b = a :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).2).2
  have small (h : ∀ b ∈ fibre F v, b = a) : (fibre F v).card < k :=
    lt_of_le_of_lt ((Finset.card_le_card (show fibre F v ⊆ {a} from
      fun b hb => Finset.mem_singleton.mpr (h b hb))).trans_eq (Finset.card_singleton _)) large
  by_cases selected : keep R D u v = true
  · have pair b (hb : b ∈ fibre F v) : ((u,a),(v,b)) ∈ R := by simpa only [selected,ite_true] using rule b hb
    have seed := (pairClose_spec (pairSeed (listNetwork qs) D)).2.1
    rcases (of_decide_eq_true selected) with rfl | separated
    · exact small (fun b hb => ((Finset.mem_filter.mp (seed (pair b hb))).2.1 rfl).symm)
    · obtain ⟨b,hb,miss⟩ := separated a ha
      apply lt_of_lt_of_le _ (cap v)
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      exact ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_product.mp (Finset.mem_filter.mp (seed (pair z hz))).1).2⟩,
        fun eqn => miss (pair b (eqn.ge (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)))⟩
  · exact small (fun b hb => by have hh := rule b hb; rwa [ite_eq_right selected] at hh)

theorem project_closed {q : Table (Fin n) (Fin d)} {D : State n d} (K : Fin n → Bool)
    {w : Fin n → Op (Fin d) m} (cl : q.ClosedRows w) (dom : DomainsClosed w D) :
    (project q D K).ClosedRows w := by
  intro x hx
  choose t ht he using fun j => Finset.mem_image.mp (hx j)
  let z := fun i => w (q.scope i) (fun j => t j i)
  have hz : q.Valid D z := q.valid_closed cl dom (fun j => (Finset.mem_filter.mp (ht j)).2)
  exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz.1,hz⟩,
    funext fun i => congrArg _ (funext fun j => congrFun (he j) i)⟩

theorem filterPins_closed_at {sub : Subsolver n d} {qs : Input n d}
    {D : State n d} (correct : ∀ u a, (u,a) ∈ D → (sub (query qs D u) (queryDom (pairs qs D) D u a) = true ↔ Sat (query qs D u) (queryDom (pairs qs D) D u a))) {w : Op (Fin d) m} (cl : ∀ q ∈ qs, q.ClosedRows (fun _ => w))
    (dom : DomainsClosed (fun _ => w) D) : DomainsClosed (fun _ => w) (filterPins sub qs D) := by
  intro u x hx
  let R := pairs qs D
  let K := keep R D u
  let Q := query qs D u
  have parent j := (Finset.mem_filter.mp (hx j)).1
  have orig := dom u x parent
  apply Finset.mem_filter.mpr; refine ⟨orig,(correct _ _ orig).mpr ?_⟩
  have sat j := (correct _ _ (parent j)).mp (Finset.mem_filter.mp (hx j)).2
  choose y hy using sat
  let s v := w (fun j => y j v)
  refine ⟨s,fun v => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,fun r => ?_⟩
  · have rows (j) : if K v then ((u,x j),(v,y j v)) ∈ R else y j v = x j :=
      (Finset.mem_filter.mp ((hy j).1 v)).2
    change (if K v then ((u,w x),(v,s v)) ∈ R else s v = w x)
    by_cases h : K v = true
    · rw [ite_eq_left h]
      apply pairClose_closed (pairSeed_closed (fun r => cl _ (qs.get_mem r)) dom)
      intro j; have hh := rows j; rwa [ite_eq_left h] at hh
    · rw [ite_eq_right h]; exact congrArg w (funext fun j => by have hh := rows j; rwa [ite_eq_right h] at hh)
  · have mem := (query qs D u).get_mem r
    obtain ⟨q,hq,eqn⟩ := List.mem_map.mp mem
    have closed : (Q.get r).ClosedRows (fun _ => w) := eqn ▸ project_closed K (cl q hq) dom
    exact closed (fun j => y j ∘ (Q.get r).scope) (fun j => (hy j).2 r)

theorem filterPins_closed {sub : Subsolver n d} {qs : Input n d} (correct : PinCorrect sub qs)
    {D : State n d} {w : Op (Fin d) m} (cl : ∀ q ∈ qs, q.ClosedRows (fun _ => w))
    (dom : DomainsClosed (fun _ => w) D) : DomainsClosed (fun _ => w) (filterPins sub qs D) :=
  filterPins_closed_at (correct D) cl dom

end ZhukCSP.PolyIrreducibility
