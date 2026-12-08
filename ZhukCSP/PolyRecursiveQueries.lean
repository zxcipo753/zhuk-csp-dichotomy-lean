import ZhukCSP.PolyComponentDomains
import ZhukCSP.PolyFrontierRank

namespace ZhukCSP.PolySolve

open Search PolyIrreducibility PolyLaws PolyLaws.Parameters PolyPreprocess PolyProjection PolyWeakening PolyCheckTuple
variable {w : Op (Fin d) (m+2)} {D : State n d}

def largest (D : State n d) := Finset.univ.sup (fun v => (fibre D v).card)

theorem largest_cap (D : State n d) : Cap (largest D) D := fun v => Finset.le_sup (f := fun v => (fibre D v).card) (Finset.mem_univ v)

def recursionRank (k : Nat) (qs : Input n d) (D : State n d) :=
  largest D * (PolyComplexity.relationHeight d k + 1) + maximumRank k qs D

theorem rank_mono {D E : State n d} (sub : E ⊆ D) (qs : Input n d) (k) :
    recursionRank k qs E ≤ recursionRank k qs D := by
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Finset.sup_le fun v _ => cap_subset sub (largest_cap D) v))
    (maximum_mono qs k sub)

theorem rank_drop_domain {Q qs : Input n d} {D E : State n d} (bound : ArityBound k Q)
    (big : 0 < largest D) (smaller : ∀ v, (fibre E v).card < largest D) :
    recursionRank k Q E < recursionRank k qs D := by
  have cap : largest E ≤ largest D - 1 := Finset.sup_le (fun v _ => Nat.le_sub_one_of_lt (smaller v))
  have diff : largest E + 1 ≤ largest D := by omega
  have mul := Nat.mul_le_mul_right (PolyComplexity.relationHeight d k+1) diff
  rw [Nat.succ_mul] at mul
  have height := maximum_le_height bound E
  unfold recursionRank; omega

def ChildCorrect (sub : Subsolver n d) (w : Op (Fin d) m) (k budget : Nat) :=
  ∀ Q E, ArityBound k Q → ClosedInput w Q → DomainsClosed (fun _ => w) E →
    (Q = [] ∨ recursionRank k Q E < budget) → (sub Q E = true ↔ Sat Q E)

theorem projection_queries {qs : Input n d} (sub : Subsolver n d) (ok : ChildCorrect sub w k lim)
    (hw : Idempotent w) (Q : Input n d) (bounds : ArityBound k Q) (cl : ClosedInput w Q)
    (dom : DomainsClosed (fun _ => w) D) (big : 1 < largest D) (room : recursionRank k qs D ≤ lim)
    (u a) (ha : (u,a) ∈ D) : sub (query Q D u) (queryDom (pairs Q D) D u a) = true ↔
      Sat (query Q D u) (queryDom (pairs Q D) D u a) := by
  obtain ⟨table,domain⟩ := query_closed hw cl dom u a
  exact ok _ _ (query_arity bounds D u) table domain (Or.inr ((rank_drop_domain (qs := qs)
    (query_arity bounds D u) (by omega) (query_smaller Q D ha big (largest_cap D))).trans_le room))

theorem recursive_round {qs : Input n d} (sub : Subsolver n d) (ok : ChildCorrect sub w k lim)
    (hw : SpecialWNU w) {tab} (good : ValidTable w tab) (skip : pick D tab = none)
    (cl : ClosedInput w qs) (bounds : ArityBound k qs) (one : OneConsistent (listNetwork qs) D)
    (big : 1 < largest D) (room : recursionRank k qs D ≤ lim) (s : ParameterState w D) :
    RoundQueries s.layout sub qs := by
  let P := s.params
  let M := finalPool P qs sub
  let W := network M
  have inside : M ⊆ pool w D qs := FiniteDescent.subset _ (drop_sub (coversAll P sub)) _
  have bW := frontier_arity bounds M
  have clW := frontier_closed cl P.closed inside
  have pin (Q : Input n d) (bQ : ArityBound k Q) (cQ : ClosedInput w Q) (t) :
      sub Q (P.pin t) = true ↔ Sat Q (P.pin t) := by
    apply ok _ _ bQ cQ (quotient_closed P hw.1.2.1 t) (Or.inr ?_)
    exact (rank_drop_domain (qs := qs) bQ (by omega) (quotient_cap P good skip big (largest_cap D) t)).trans_le room
  refine ⟨pin qs bounds cl 0,fun N within => pin _ (frontier_arity bounds N) (frontier_closed cl P.closed within),
    ⟨projection_queries sub ok hw.1.2.1 W bW clW P.closed big room,?_⟩,?_⟩
  · intro oneW z hz
    let E := pinAt D z
    have subE : E ⊆ D := Finset.filter_subset ..
    have domE : DomainsClosed (fun _ => w) E := by
      intro v a ha
      have mem j := Finset.mem_filter.mp (ha j)
      apply Finset.mem_filter.mpr; refine ⟨P.closed v _ (fun j => (mem j).1),?_⟩
      by_cases eqn : v = z.1
      · right; exact (congrArg w (funext (fun j => (mem j).2.resolve_left (fun h => h eqn)))).trans (hw.1.2.1 _)
      · exact Or.inl eqn
    apply ok _ _ (every_arity bW w D) (every_closed W w D) domE
    by_cases empty : every w D W = []
    · exact Or.inl empty
    · apply Or.inr; apply LT.lt.trans_le _ room
      have ranked := (weaker_maximum subE w oneW bW empty).trans_le (frontier_rank one bounds inside)
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _
        (Finset.sup_le fun v _ => cap_subset subE (largest_cap D) v)) ranked
  · dsimp only; intro cc u split mask used a ha
    obtain ⟨_,nf,nl⟩ := PolyNonlinked.split_spec split
    apply ok _ _ bW clW (part_closed clW P.closed hw.1.2.1 cc ha mask (coordinate_mask_closed s.layout s.scalar mask used)) (Or.inr ?_)
    exact (rank_drop_domain (qs := qs) bW (by omega) (part_smaller mask ha nf nl cc.1 big (largest_cap D))).trans_le room

end ZhukCSP.PolySolve
