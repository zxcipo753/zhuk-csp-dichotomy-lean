import ZhukCSP.PolyWeakerInstance
import ZhukCSP.PolyWeakeningRank

namespace ZhukCSP.PolyWeakening

open Search

/-- Keep a distinct origin for each input occurrence. Rows are tagged on
their original scope so that a weakening needs no fresh variables. -/
abbrev Clause (qs : Input n d) := (i : Fin qs.length) × Finset (Tuple (Fin d) (qs.get i).arity)

def pool (w : Op (Fin d) m) (D : State n d) (qs : Input n d) : Finset (Clause qs) :=
  Finset.univ.biUnion fun i : Fin qs.length =>
    let q := qs.get i
    (insert (q.rows.filter (q.Valid D)) (supersets w D q)).image (Sigma.mk i)

def holds (s : Fin n → Fin d) {qs : Input n d} (c : Clause qs) :=
  s ∘ (qs.get c.1).scope ∈ c.2

theorem pool_spec {qs : Input n d} {w : Op (Fin d) m} {D : State n d} {s} (dom : InDomain s D) :
    (∀ c ∈ pool w D qs, holds s c) ↔ NetworkSolution (listNetwork qs) D s := by
  constructor
  · intro h; refine ⟨dom,fun i => ?_⟩
    let q := qs.get i
    have mem : (⟨i,q.rows.filter (q.Valid D)⟩ : Clause qs) ∈ pool w D qs :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_insert_self ..)⟩
    exact (Finset.mem_filter.mp (h _ mem)).1
  · intro sol c hc
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hi
    have row : (qs.get i).Valid D (s ∘ (qs.get i).scope) := ⟨sol.2 i,fun _ => dom _,fun _ _ e => congrArg s e⟩
    rcases Finset.mem_insert.mp hU with rfl | ok
    · exact Finset.mem_filter.mpr ⟨row.1,row⟩
    · exact ((all_supersets ..).mp ok).2.1 _ row

theorem pool_bound (w : Op (Fin d) m) (D : State n d) (qs : Input n d)
    (arity : ∀ q ∈ qs, q.arity ≤ k) :
    (pool w D qs).card ≤ qs.length*(2^(rowBudget d k)+1) := by
  unfold pool
  apply (Finset.card_biUnion_le).trans
  calc
    _ ≤ ∑ _i : Fin qs.length, (2^rowBudget d k+1) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.card_image_le.trans
      apply (Finset.card_insert_le ..).trans
      apply Nat.add_le_add_right
      apply (alternatives_bound ..).trans
      apply Nat.pow_le_pow_right (by decide)
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (arity _ (qs.get_mem i)))
    _ = _ := by simp

/-- An erased clause has no strictly stronger surviving clause of the
same origin. Every strictly weaker clause of that origin stays available. -/
def minimal {qs : Input n d} (M : Finset (Clause qs)) (c : Clause qs) : Bool :=
  decide (∀ U : Finset (Tuple (Fin d) (qs.get c.1).arity), Sigma.mk c.1 U ∈ M → ¬ U ⊂ c.2)

def removable {qs : Input n d} (full : Finset (Clause qs) → Bool) (M : Finset (Clause qs)) :=
  M.filter (fun c => minimal M c && !full (M.erase c))

def drop {qs : Input n d} (full : Finset (Clause qs) → Bool) (M : Finset (Clause qs)) :=
  let candidates := removable full M
  let count := candidates.card + M.card + 1
  match (ordered candidates).head? with
  | none => (M,count)
  | some c => (M.erase c,count)

theorem drop_sub {qs : Input n d} (full : Finset (Clause qs) → Bool) (M) : (drop full M).1 ⊆ M := by
  unfold drop; dsimp only; split
  · exact Finset.Subset.refl _
  · exact Finset.erase_subset ..

def crucial {qs : Input n d} (full : Finset (Clause qs) → Bool) (M : Finset (Clause qs)) :=
  FiniteDescent.run (drop full) (drop_sub full) M

theorem crucial_spec {qs : Input n d} (full : Finset (Clause qs) → Bool) (M : Finset (Clause qs))
    (miss : full M = false) :
    let F := (crucial full M).1
    F ⊆ M ∧ full F = false ∧ (∀ c ∈ F, minimal F c = true → full (F.erase c) = true) ∧
      (crucial full M).2 ≤ (M.card+1)*(2*M.card+1) := by
  intro F
  have stays (X : Finset (Clause qs)) (hx : full X = false) : full (drop full X).1 = false := by
    unfold drop; dsimp only; split
    · exact hx
    next c eqn =>
      have hc := List.mem_of_mem_head? (show c ∈ (ordered (removable full X)).head? from eqn)
      have mem : c ∈ removable full X := by simpa [ordered] using hc
      simpa using (Bool.and_eq_true_iff.mp (Finset.mem_filter.mp mem).2).2
  have fixed : (drop full F).1 = F := FiniteDescent.fixed _ (drop_sub full) M
  refine ⟨FiniteDescent.subset _ (drop_sub full) M,
    FiniteDescent.invariant _ (drop_sub full) _ stays M miss,?_,?_⟩
  · intro c hc hm
    by_contra! h
    have mem : c ∈ removable full F := Finset.mem_filter.mpr ⟨hc,by simp [hm,h]⟩
    have inList : c ∈ ordered (removable full F) := by simpa [ordered] using mem
    unfold drop at fixed; dsimp only at fixed; split at fixed
    next e => simp [List.head?_eq_none_iff.mp e] at inList
    next b e =>
      have hb := List.mem_of_mem_head? (show b ∈ (ordered (removable full F)).head? from e)
      have picked : b ∈ removable full F := by simpa [ordered] using hb
      exact Finset.notMem_erase b F (fixed.ge (Finset.mem_filter.mp picked).1)
  · apply FiniteDescent.cost_le; intro X sub
    have le := Finset.card_le_card sub
    have card : (removable full X).card ≤ X.card := Finset.card_le_card (Finset.filter_subset ..)
    unfold drop; dsimp only; split <;> dsimp only <;> omega

end ZhukCSP.PolyWeakening
