import ZhukCSP.PolyWeakening

namespace ZhukCSP.PolyWeakening

def mass (U : Finset (Tuple (Fin d) k)) := ∑ i : Fin k, (U.image (fun x => x i)).card

def rowBudget (d k : Nat) := (d+1)^k

def rank (d k : Nat) {h : Nat} (U : Finset (Tuple (Fin d) h)) :=
  (h*(k*d+1) + mass U)*(rowBudget d k+1) + (rowBudget d k - U.card)

theorem mass_bound (U : Finset (Tuple (Fin d) h)) : mass U ≤ h*d := by
  calc
    _ ≤ ∑ _i : Fin h, d := Finset.sum_le_sum (fun i _ => by simpa using (U.image (fun x => x i)).card_le_univ)
    _ = _ := by simp

theorem row_bound (U : Finset (Tuple (Fin d) h)) (hk : h ≤ k) : U.card ≤ rowBudget d k := by
  have bound : U.card ≤ d^h := by simpa using U.card_le_univ
  exact bound.trans ((Nat.pow_le_pow_left (Nat.le_succ _) h).trans (Nat.pow_le_pow_right (by omega) hk))

theorem strict_relaxation {U V : Finset (Tuple (Fin d) h)} (hk : h ≤ k)
    (le : U ⊂ V) (same : mass U = mass V) : rank d k V < rank d k U := by
  have a := Finset.card_lt_card le
  have b := row_bound V hk
  unfold rank; rw [same]; omega

theorem smaller_arity (U : Finset (Tuple (Fin d) h)) (V : Finset (Tuple (Fin d) j)) (lt : j < h)
    (hk : h ≤ k) : rank d k V < rank d k U := by
  have m := (mass_bound V).trans (Nat.mul_le_mul_right d (by omega : j ≤ k))
  have lt' : j*(k*d+1)+mass V < h*(k*d+1)+mass U := by
    have := Nat.mul_le_mul_right (k*d+1) lt
    rw [Nat.succ_mul] at this; omega
  have sep := Nat.mul_le_mul_right (rowBudget d k+1) lt'
  rw [Nat.succ_mul] at sep; unfold rank; omega

/-- Intersecting with a Cartesian domain box either changes no rows or
strictly shrinks a unary projection. The inverse row-cardinality term
therefore cannot make this operation increase the relation rank. -/
theorem restrict_rank (U : Finset (Tuple (Fin d) h)) (P : Fin h → Fin d → Bool) (k : Nat) :
    rank d k (U.filter (fun x => ∀ i, P i (x i) = true)) ≤ rank d k U := by
  let V := U.filter (fun x => ∀ i, P i (x i) = true)
  have sub : V ⊆ U := Finset.filter_subset ..
  by_cases eqn : V = U
  · change rank d k V ≤ rank d k U; rw [eqn]
  have diff : ∃ i, V.image (fun x => x i) ⊂ U.image (fun x => x i) := by
    obtain ⟨x,hx,miss⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eqn⟩)
    have reject : ¬ ∀ i, P i (x i) = true := fun all => miss (Finset.mem_filter.mpr ⟨hx,all⟩)
    push Not at reject
    obtain ⟨i,bad⟩ := reject
    refine ⟨i,Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image sub,fun he => ?_⟩⟩
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp (he.ge (Finset.mem_image_of_mem (fun z => z i) hx))
    have accept := (Finset.mem_filter.mp hy).2 i
    simp_all
  obtain ⟨i,sm⟩ := diff
  have lt : mass V < mass U := Finset.sum_lt_sum
    (fun _ _ => Finset.card_le_card (Finset.image_subset_image sub))
    ⟨i,Finset.mem_univ _,Finset.card_lt_card sm⟩
  have sep := Nat.mul_le_mul_right (rowBudget d k + 1) lt
  rw [Nat.succ_mul] at sep
  change rank d k V ≤ rank d k U
  simp only [rank,Nat.add_mul]; omega

end ZhukCSP.PolyWeakening
