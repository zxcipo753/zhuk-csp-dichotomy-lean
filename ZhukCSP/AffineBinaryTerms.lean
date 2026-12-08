import ZhukCSP.LinearStarSubalgebras

namespace ZhukCSP.Simplified

/-- Interpreting a binary term and then applying it once more with a heap
translation recovers the second point in every idempotent sum algebra. -/
def binaryRecovery (w : Op A (m+2)) (t : Term (oneOpSig (m+2)) (Fin 2)) (a b : A) : A :=
  let s := t.eval (singleAlg w) ![b,a]
  t.eval (singleAlg w) ![s,heapMinor w s a b]

theorem hom_binaryRecovery {w : Op A (m+2)} {v : Op H (m+2)} {f : A → H}
    (hom : AlgHom (singleAlg w) (singleAlg v) f) (t : Term (oneOpSig (m+2)) (Fin 2)) (a b : A) :
    f (binaryRecovery w t a b) = binaryRecovery v t (f a) (f b) := by
  have ev (x y : A) : f (t.eval (singleAlg w) ![x,y]) = t.eval (singleAlg v) ![f x,f y] := by
    rw [hom_term hom]; apply congrArg (t.eval (singleAlg v)); funext i; fin_cases i <;> rfl
  have heap (x y z : A) : f (heapMinor w x y z) = heapMinor v (f x) (f y) (f z) := by
    refine (hom () _).trans (congrArg v ?_); funext i
    refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  unfold binaryRecovery; rw [ev,heap,ev]

theorem sum_binaryRecovery [AddCommGroup A] (hi : Idempotent (sumOp (K := A) (m+2)))
    (t : Term (oneOpSig (m+2)) (Fin 2)) (a b : A) :
    binaryRecovery (sumOp (m+2)) t a b = b := by
  let M := singleAlg (sumOp (K := A) (m+2))
  let s := t.eval M ![b,a]
  have idem (c : A) := term_idem (M := M) (fun _ => hi) t c
  have split : (![b,a] : Fin 2 → A) + ![0,b-a] = fun _ => b := by
    funext i; fin_cases i <;> simp
  have top : s + t.eval M ![0,b-a] = b := by
    rw [← sum_term_add,split]; exact idem b
  have shift : (fun _ : Fin 2 => s) + ![0,b-a] = ![s,s-a+b] := by
    funext i; fin_cases i <;> simp
    abel
  change t.eval M ![s,heapMinor (sumOp (m+2)) s a b] = b
  rw [heapMinor,sum_heap_minor m hi,← shift,sum_term_add,idem]
  exact top

/-- An equational criterion for binary-absorption freeness. It descends
through arbitrary quotients and is simultaneous across all the linear tags. -/
theorem binaryFree_of_recovery {w : Op A (m+2)}
    (recover : ∀ (t : Term (oneOpSig (m+2)) (Fin 2)) a b, binaryRecovery w t a b = b) :
    BinaryFree (singleAlg w) := by
  intro U ab live
  obtain ⟨a,ha⟩ := live
  obtain ⟨_,_,_,_,t,absorbs⟩ := ab
  apply Set.eq_univ_iff_forall.mpr; intro b
  let s := t.eval (singleAlg w) ![b,a]
  have hs : s ∈ U := absorbs _ 0 (fun _ => trivial) (by intro i hi; fin_cases i <;> simp_all)
  rw [← recover t a b]
  exact absorbs ![s,heapMinor w s a b] 1 (fun _ => trivial) (by intro i hi; fin_cases i <;> simp_all)

variable {X : StrategyCarrier m}

/-- The same binary identity holds on any inhabited subalgebra inside one
star block, even when that block is proper in the quotient. -/
theorem linear_block_recovery (lin : LinearEquality X) (B : Subalg X)
    (bound : ∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar (equalityCongruence (algebra X)) a b)
    (t : Term (oneOpSig (m+2)) (Fin 2)) (a b : B.alg) : binaryRecovery B.alg.op t a b = b := by
  obtain ⟨H,diag⟩ := linear_star_bridge lin
  let F := restrict_diagonal_bridge H lin.1 B (fun a b => (diag _ _).mpr (bound _ a.property _ b.property))
  let _ : Fintype B.alg := B.alg.finite
  let _ : Nonempty B.alg := B.live.to_subtype
  obtain ⟨G⟩ := normalized_bridge_group B.alg.special F (fun a b => bound _ a.property _ b.property)
  let _ := G.group
  let e : B.alg ≃ B.alg := Equiv.refl _
  have law : B.alg.op = sumOp (K := B.alg) (m+2) := funext (sum_of_invariant_difference e
    (fun a b c d h => (G.difference ..).mp (F.closed a b c d (fun j => (G.difference ..).mpr (h j)))))
  exact law ▸ sum_binaryRecovery (law ▸ B.alg.special.1.2.1) t a b

end ZhukCSP.Simplified
