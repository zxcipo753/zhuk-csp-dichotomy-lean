import ZhukCSP.PolyInitialBounds

namespace ZhukCSP.PolyLinear

/-- Each independent prime coordinate at least doubles the size of the
product covered by the quotient map. -/
theorem Chart.card_bound [Fintype A] {w : Op A m} (C : Chart w) :
    2 ^ Fintype.card C.I ≤ Fintype.card A := by
  classical
  let _ (i : C.I) : Fact (C.p i).Prime := ⟨C.prime i⟩
  calc
    _ = ∏ _i : C.I, 2 := by simp
    _ ≤ ∏ i, C.p i := Finset.prod_le_prod (fun i _ => (C.prime i).two_le)
    _ = Fintype.card ((i : C.I) → ZMod (C.p i)) := by simp [Fintype.card_pi]
    _ ≤ _ := Fintype.card_le_of_surjective C.read C.onto

end ZhukCSP.PolyLinear

namespace ZhukCSP.PolyPreprocess

open Search PolyLaws

theorem group_count (cols : Fin n → ChartData d) :
    ∑ i, (group cols i).length = (places cols).length := by
  let ps := characteristics cols
  have distinct : Function.Injective ps.get := List.nodup_iff_injective_get.mp (List.nodup_dedup ..)
  have count (xs : List (Place cols)) :
      (∑ i : Fin ps.length, (xs.filter (fun t => (entry cols t).modulus == ps.get i)).length) = xs.length := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      have test (i : Fin ps.length) : ((entry cols t).modulus == ps.get i) = decide (blockOf cols t = i) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,decide_eq_true_eq]
        rw [← block_prime_eq cols t]
        exact distinct.eq_iff
      have expand (i : Fin ps.length) :
          ((t :: xs).filter (fun a => (entry cols a).modulus == ps.get i)).length =
            (xs.filter (fun a => (entry cols a).modulus == ps.get i)).length +
              (if blockOf cols t = i then 1 else 0) := by
        rw [List.filter_cons,test]; split <;> simp_all
      simp only [expand,Finset.sum_add_distrib,ih,List.length_cons]
      simp
  exact count _

theorem initial_dimension_log {w : Op (Fin d) m} {D : State n d}
    (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) :
    (initial dom cols ok).totalDim ≤ n * d.log2 := by
  have width v : (cols v).length ≤ d.log2 := by
    let C := decode dom v (cols v) (ok v)
    have size : 2 ^ (cols v).length ≤ d := by
      have small := Fintype.card_le_of_injective (fun z : DomainAt D v => z.val) Subtype.val_injective
      apply (show 2 ^ (cols v).length ≤ Fintype.card (DomainAt D v) from by
        simpa only [show C.I = Fin (cols v).length from rfl,Fintype.card_fin] using C.card_bound).trans
      simpa using small
    exact (Nat.le_log2 (Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le size))).mpr size
  change (∑ i, (group cols i).length) ≤ _
  rw [group_count]
  calc
    _ = ∑ v, (cols v).length := by simp [places,List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
    _ ≤ ∑ _v : Fin n, d.log2 := Finset.sum_le_sum (fun v _ => width v)
    _ = _ := by simp

end ZhukCSP.PolyPreprocess
