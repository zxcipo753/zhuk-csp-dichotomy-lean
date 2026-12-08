import ZhukCSP.PolyInitialParameters

namespace ZhukCSP.PolyPreprocess

open Search PolyLaws PolyIrreducibility

variable {w : Op (Fin d) (m+2)} {D : State n d}

theorem modulus_witness (cols : Fin n → ChartData d) (i : Fin (characteristics cols).length) :
    ∃ t : Place cols, (entry cols t).modulus = (characteristics cols).get i := by
  obtain ⟨t,_,e⟩ := List.mem_map.mp (List.mem_dedup.mp ((characteristics cols).get_mem i))
  exact ⟨t,e⟩

theorem initial_scalar_ok (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (idem : Idempotent w) :
    PolySolve.scalarOK (initial dom cols ok) := by
  intro i
  obtain ⟨⟨v,j⟩,e⟩ := modulus_witness cols i
  let C := decode dom v (cols v) (ok v)
  let f := C.coord j
  have hp : Idempotent (sumOp (K := ZMod f.p) (m+2)) := by
    intro z; obtain ⟨a,rfl⟩ := f.onto z
    exact (f.law (fun _ => a)).symm.trans (congrArg f.read (Subtype.ext (idem a.val)))
  change Idempotent (sumOp (K := ZMod ((characteristics cols).get i)) (m+2))
  rw [← e]; exact hp

theorem prime_count (cols : Fin n → ChartData d) (ok : ∀ v, ChartExact w (fibre D v) (cols v)) :
    (characteristics cols).length ≤ d+1 := by
  have bound (i : Fin (characteristics cols).length) : (characteristics cols).get i ≤ d := by
    obtain ⟨⟨v,j⟩,e⟩ := modulus_witness cols i
    rw [← e]; exact ((ok v).choose_spec.2.1 _ ((cols v).get_mem j)).2.1.trans
      (by simpa using (fibre D v).card_le_univ)
  let f (i : Fin (characteristics cols).length) : Fin (d+1) := ⟨_,Nat.lt_succ_of_le (bound i)⟩
  have distinct := List.nodup_iff_injective_get.mp (List.nodup_dedup ((places cols).map (fun t => (entry cols t).modulus)))
  simpa using Fintype.card_le_of_injective f (fun _ _ h => distinct (congrArg Fin.val h))

theorem slot_count (cols : Fin n → ChartData d) (ok : ∀ v, ChartExact w (fibre D v) (cols v)) :
    (places cols).length ≤ n*d := by
  have width v := (ok v).choose_spec.1.trans (show (fibre D v).card ≤ d by simpa using (fibre D v).card_le_univ)
  have len : (places cols).length = ∑ v, (cols v).length := by
    simp [places,List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn]
  rw [len]
  calc
    _ ≤ ∑ _v : Fin n, d := Finset.sum_le_sum (fun v _ => width v)
    _ = _ := by simp

theorem initial_dimension (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) :
    (initial dom cols ok).totalDim ≤ (d+1)*(n*d) := by
  have width (i) : (group cols i).length ≤ n*d :=
    (List.length_filter_le ..).trans (slot_count cols ok)
  change (∑ i, (group cols i).length) ≤ _
  apply (Finset.sum_le_sum (fun i _ => width i)).trans
  simpa using Nat.mul_le_mul_right (n*d) (prime_count cols ok)

/-- Enter the linked equation loop directly with concrete fixed-template
quotient tables. The caller supplies the decisions used for projected,
weakened and quotient-pinned networks. -/
theorem initial_loop_sound (dom : DomainsClosed (fun _ => w) D) (cols : Fin n → ChartData d)
    (ok : ∀ v, ChartExact w (fibre D v) (cols v)) (sub : Subsolver n d)
    (correct : ∀ Q E, sub Q E = true ↔ Sat Q E) (laws : LinearWeakeningLaw w) (hw : SpecialWNU w)
    (qs : Input n d) (cl : PolySolve.ClosedInput w qs)
    (free : ∀ v, BinaryFree (singleAlg (domainOp dom v)) ∧ CenterFree (domainOp dom v))
    {b} (hit : PolySolve.tryLinear (initial dom cols ok) sub qs = some b) : b = true ↔ Sat qs D :=
  (PolySolve.linearLoop_correct sub correct laws hw qs cl (fun _ => free) _ _ _ hit).trans (initial_sat dom cols ok qs)

end ZhukCSP.PolyPreprocess
