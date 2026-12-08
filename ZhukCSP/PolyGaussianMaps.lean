import ZhukCSP.PolyGaussianParameters

namespace ZhukCSP.PolyGaussian

open Gaussian

theorem eval_injective [Field K] [DecidableEq K] {rs : List (Row K n)} {F} (mem : F ∈ parametrize n rs) :
    Function.Injective F.eval := by
  induction n with
  | zero =>
    unfold parametrize at mem; split at mem
    next => cases mem; exact Function.injective_id
    next => contradiction
  | succ n ih =>
    cases e : pivot rs with
    | none =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      change Function.Injective (fun x : Tuple K (G.dim+1) => Fin.cons (α := fun _ : Fin (n+1) => K) (x 0) (G.eval (Fin.tail x)))
      intro x y eqn
      have h := congrFun eqn 0
      have t := congrArg (fun a : Tuple K (n+1) => Fin.tail a) eqn
      simp only [Fin.tail_cons] at t
      apply Fin.cons_self_tail x ▸ Fin.cons_self_tail y ▸ congrArg₂ (Fin.cons (α := fun _ => K)) h (ih hm t)
    | some p =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      intro x y eqn
      apply ih hm
      simpa only [forcedHead,extend,Fin.tail_cons] using congrArg (fun a : Tuple K (n+1) => Fin.tail a) eqn

theorem full_dim_onto [Field K] [DecidableEq K] {rs : List (Row K n)} {F} (mem : F ∈ parametrize n rs)
    (width : F.dim = n) : Function.Surjective F.eval := by
  induction n with
  | zero => unfold parametrize at mem; split at mem <;> first | contradiction | cases mem; exact Function.surjective_id
  | succ n ih =>
    cases e : pivot rs with
    | none =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      intro x
      obtain ⟨y,hy⟩ := ih hm (Nat.succ.inj width) (Fin.tail x)
      exact ⟨Fin.cons (x 0) y,by simp [freeHead,hy,Fin.tail_cons]⟩
    | some p =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      have le := dim_le hm
      change G.dim = n+1 at width
      omega

theorem scalar_dot_sum [Field K] (r : Row K n) (x : Fin m → Tuple K n) :
    r.dot (∑ j, x j) = ∑ j, r.dot (x j) := by
  simp only [Row.dot,Finset.sum_apply,Finset.mul_sum]
  exact Finset.sum_comm

/-- Over a field where the polymorphism is the idempotent sum, the
back-substitution map preserves the entire operation, including constants. -/
theorem eval_sum [Field K] [DecidableEq K] (idem : Idempotent (sumOp (K := K) m))
    {rs : List (Row K n)} {F} (mem : F ∈ parametrize n rs) (x : Fin m → Tuple K F.dim) :
    F.eval (∑ j, x j) = ∑ j, F.eval (x j) := by
  induction n with
  | zero =>
    unfold parametrize at mem; split at mem
    next => cases mem; rfl
    next => contradiction
  | succ n ih =>
    cases e : pivot rs with
    | none =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      change Fin m → Tuple K (G.dim+1) at x
      have tailSum : Fin.tail (∑ j, x j) = ∑ j, Fin.tail (x j) := by funext i; simp [Fin.tail,Finset.sum_apply]
      change Fin.cons (α := fun _ : Fin (n+1) => K) ((∑ j, x j) 0) (G.eval (Fin.tail (∑ j, x j))) =
        ∑ j, Fin.cons (x j 0) (G.eval (Fin.tail (x j)))
      rw [tailSum,ih hm]
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [Finset.sum_apply]
      · simp [Finset.sum_apply]
    | some p =>
      obtain ⟨G,hm,rfl⟩ := map_mem.mp (by simpa only [parametrize,e] using mem)
      change Fin m → Tuple K G.dim at x
      have h := ih hm x
      change extend (some p) (G.eval (∑ j, x j)) = ∑ j, extend (some p) (G.eval (x j))
      rw [h]
      funext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp only [extend,Fin.cons_zero,Finset.sum_apply,scalar_dot_sum]
        simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_sub_distrib,show (∑ _ : Fin m, p.rhs) = p.rhs from idem _]
      · simp [extend,Finset.sum_apply]

end ZhukCSP.PolyGaussian
