import ZhukCSP.AffineTables
import ZhukCSP.Consistency

namespace ZhukCSP.Gaussian

/-- Scatter local coefficients to global variables, adding contributions from
every occurrence of a repeated variable in the scope. -/
def scatter [Field K] (v : Fin k → Fin n) (r : Row K k) : Row K n :=
  ⟨Vector.ofFn (fun j => ∑ i, if v i = j then r.coeff.get i else 0),r.rhs⟩

theorem scatter_dot [Field K] (v : Fin k → Fin n) (r : Row K k) (x : Tuple K n) :
    (scatter v r).dot x = r.dot (x ∘ v) := by
  unfold Row.dot
  have coeff (j : Fin n) : (scatter v r).coeff.get j = ∑ i, if v i = j then r.coeff.get i else 0 := by
    change (Vector.ofFn _)[j.val] = _; simp
  simp only [coeff,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]; simp

def compileTables (p : Nat) [Fact p.Prime] (qs : List (Table (Fin n) (ZMod p))) :
    List (Row (ZMod p) n) :=
  qs.flatMap (fun q => (tableEquations p q.rows).map (scatter q.scope))

theorem compileTables_iff (p : Nat) [Fact p.Prime] (qs : List (Table (Fin n) (ZMod p)))
    (h : ∀ q ∈ qs, HeapClosed (↑q.rows : Set (Tuple (ZMod p) q.arity))) (s : Tuple (ZMod p) n) :
    Satisfies (compileTables p qs) s ↔ ∀ q ∈ qs, q.Satisfied s := by
  constructor
  · intro sol q hq; apply (tableEquations_spec p q.rows (h q hq) _).mp
    intro r hr
    exact (scatter_dot q.scope r s).symm.trans (sol _ (List.mem_flatMap.mpr
      ⟨q,hq,List.mem_map.mpr ⟨r,hr,rfl⟩⟩))
  · rintro sol _ hm
    obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,hmem,heq⟩ := List.mem_map.mp hr
    subst_vars
    exact (scatter_dot q.scope r s).trans (((tableEquations_spec p q.rows (h q hq) _).mpr (sol q hq)) r hmem)

theorem affineCSP_decision (p : Nat) [Fact p.Prime] (qs : List (Table (Fin n) (ZMod p)))
    (h : ∀ q ∈ qs, HeapClosed (↑q.rows : Set (Tuple (ZMod p) q.arity))) :
    (solve n (compileTables p qs)).isSome = true ↔ ∃ s, ∀ q ∈ qs, q.Satisfied s := by
  rw [solve_isSome_iff]; exact exists_congr (compileTables_iff p qs h)

/-- A lift from a quotient is automatic when the old tables are full inverse
images of the quotient tables under the coordinate maps. -/
theorem saturated_affine_lift (p : Nat) [Fact p.Prime] (qs : List (Table (Fin n) (ZMod p)))
    (orig : (q : Table (Fin n) (ZMod p)) → Rel A q.arity)
    (f : Fin n → A → ZMod p) (onto : ∀ v, Function.Surjective (f v))
    (sat : ∀ q ∈ qs, ∀ t, orig q t ↔ (fun i => f (q.scope i) (t i)) ∈ q.rows)
    (h : ∀ q ∈ qs, HeapClosed (↑q.rows : Set (Tuple (ZMod p) q.arity))) :
    (solve n (compileTables p qs)).isSome = true ↔ ∃ s : Fin n → A, ∀ q ∈ qs, orig q (s ∘ q.scope) := by
  rw [affineCSP_decision p qs h]
  constructor
  · rintro ⟨s,hs⟩; choose t ht using fun v => onto v (s v)
    refine ⟨t,fun q hq => (sat q hq _).mpr ?_⟩
    simpa only [Table.Satisfied,Function.comp_def,ht] using hs q hq
  · rintro ⟨s,hs⟩; exact ⟨fun v => f v (s v),fun q hq => (sat q hq _).mp (hs q hq)⟩

private theorem flatMap_bound (l : List α) (f : α → List β) (b : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ b) : (l.flatMap f).length ≤ l.length*b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have head := h a (by simp)
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

theorem vectors_bound (p n : Nat) : (vectors p n).length ≤ p^n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    calc
      _ ≤ (residues p).length * p^n := flatMap_bound _ _ _ (fun _ _ => by simpa using ih)
      _ = _ := by simp [residues,pow_succ,Nat.mul_comm]

theorem tableEquations_bound (p : Nat) [Fact p.Prime] (U : Finset (Tuple (ZMod p) n)) :
    (tableEquations p U).length ≤ p^(n+1) := by
  calc
    _ ≤ (vectors p n).length * p := flatMap_bound _ _ _ (fun c _ => by
      rw [List.length_map]; simpa [residues] using List.length_filter_le _ (residues p))
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ (vectors_bound p n)

theorem affineCSP_field_bound (p : Nat) [Fact p.Prime] (k : Nat) (qs : List (Table (Fin n) (ZMod p)))
    (arity : ∀ q ∈ qs, q.arity ≤ k) :
    (measuredSolve n (compileTables p qs)).2 ≤ 4*(qs.length*p^(k+1)+1)*(n+1)^2 := by
  have len : (compileTables p qs).length ≤ qs.length*p^(k+1) := by
    apply flatMap_bound; intro q hq; rw [List.length_map]
    exact (tableEquations_bound p q.rows).trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by have := arity q hq; omega))
  exact (measuredSolve_bound ..).trans (by gcongr)

/-- The Gaussian decision procedure applies directly to tables preserved by an
idempotent prime-field sum, without a separately supplied presentation by equations. -/
theorem sumCSP_decision (p m : Nat) [Fact p.Prime] (qs : List (Table (Fin n) (ZMod p)))
    (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (compat : ∀ q ∈ qs, Preserves (sumOp (m+2)) (fun t => t ∈ q.rows)) :
    (solve n (compileTables p qs)).isSome = true ↔ ∃ s, ∀ q ∈ qs, q.Satisfied s :=
  affineCSP_decision p qs (fun q hq => (sum_invariant_iff_heap m hi _).mp (compat q hq))

end ZhukCSP.Gaussian
