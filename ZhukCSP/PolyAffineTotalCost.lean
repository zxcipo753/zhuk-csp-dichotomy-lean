import ZhukCSP.PolyAffineBitCost

namespace ZhukCSP.PolyAffine

variable {S : Signature} {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime]

/-- Size parameters for the finite input language, independent of the instance. -/
def templateBound (L : Language S p dim) :=
  2 + k + Fintype.card S.Sym + Finset.univ.sup (fun i : Fin k =>
    p i + dim i + Finset.univ.sup (fun r : S.Sym => S.ar r * dim i + (L.rows r i).length))

theorem local_bounds (L : Language S p dim) (a : Atom S (Fin n)) (i : Fin k) :
    dim i ≤ templateBound L ∧ p i ≤ templateBound L ∧
    (atomRows L a i).length ≤ templateBound L ∧ localWidth a (dim i) ≤ templateBound L := by
  let b (i : Fin k) := p i + dim i +
    Finset.univ.sup (fun r : S.Sym => S.ar r * dim i + (L.rows r i).length)
  have outer := Finset.le_sup (f := b) (Finset.mem_univ i)
  unfold templateBound
  dsimp only [b] at outer
  cases a with
  | eq u v => simp only [atomRows,List.length_map,List.length_finRange,localWidth]; omega
  | rel r v =>
    have inner := Finset.le_sup (f := fun r : S.Sym => S.ar r * dim i + (L.rows r i).length) (Finset.mem_univ r)
    simp only [atomRows,List.length_map,localWidth]; omega

def foldBlocks (f : Fin k → Bool × Nat) : List (Fin k) → Bool × Nat
  | [] => (true,1)
  | i :: rest =>
    let (b,t) := f i
    if b then let tail := foldBlocks f rest; (tail.1,t+tail.2+1) else (false,t+1)

theorem fold_spec (f : Fin k → Bool × Nat) (xs : List (Fin k)) (M : Nat)
    (bound : ∀ i ∈ xs, (f i).2 ≤ M) :
    ((foldBlocks f xs).1 = true ↔ ∀ i ∈ xs, (f i).1 = true) ∧
    (foldBlocks f xs).2 ≤ xs.length*(M+1)+1 := by
  induction xs with
  | nil => simp [foldBlocks]
  | cons i xs ih =>
    obtain ⟨hr,hc⟩ := ih (fun j hj => bound _ (List.mem_cons_of_mem _ hj))
    have b := bound i (by simp)
    cases e : (f i).1 <;> simp only [foldBlocks,e,Bool.false_eq_true,ite_false,ite_true,List.length_cons,
      List.forall_mem_cons,Nat.succ_mul,false_and,true_and,iff_self] <;> first | exact ⟨hr,by omega⟩ | omega

def measured (L : Language S p dim) (qs : List (Atom S (Fin n))) :=
  foldBlocks (block L (templateBound L) qs) (List.finRange k)

theorem measured_correct (L : Language S p dim) (qs : List (Atom S (Fin n))) :
    (measured L qs).1 = decide L qs := by
  apply Bool.eq_iff_iff.mpr
  have bound i := block_bound L (templateBound L) qs i (fun a _ => (local_bounds L a i).2.2)
    (local_bounds L (Atom.eq (V := Fin 1) 0 0) i).1
  unfold measured; rw [(fold_spec _ (List.finRange k) _ (fun i _ => bound i)).1]
  simp only [decide,List.all_eq_true,List.mem_finRange,forall_const,block_correct,Gaussian.solve_isSome_iff]

/-- End-to-end cost of compiling scoped mixed-prime equations and deciding
the resulting blocks, including short-circuiting at an inconsistent block. -/
theorem affine_bit_complexity (L : Language S p dim) (qs : List (Atom S (Fin n))) :
    ((measured L qs).1 = true ↔ ∃ s, ∀ a ∈ qs, a.eval L.template s) ∧
    (measured L qs).2 ≤ (k+1)*(8192*(templateBound L+1)^6+2)*(n+qs.length+1)^5 := by
  refine ⟨(measured_correct L qs) ▸ decide_iff L qs,?_⟩
  let B := templateBound L
  have bound i := block_bound L B qs i (fun a _ => (local_bounds L a i).2.2)
    (local_bounds L (Atom.eq (V := Fin 1) 0 0) i).1
  have h := (fold_spec _ (List.finRange k) _ (fun i _ => bound i)).2
  rw [List.length_finRange] at h
  apply h.trans
  change k*(8192*(B+1)^6*(n+qs.length+1)^5+1)+1 ≤ _
  have aux (x y : Nat) (hy : 1 ≤ y) : k*(x*y+1)+1 ≤ (k+1)*(x+2)*y := by
    nlinarith [Nat.mul_le_mul_left k hy]
  exact aux _ _ (Nat.pow_pos (Nat.zero_lt_succ _) (n := 5))

end ZhukCSP.PolyAffine
