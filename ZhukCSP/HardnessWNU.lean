import ZhukCSP.HardnessDiagonal

namespace ZhukCSP

theorem coordinate_taylor {M : Alg S A} (idem : M.Idem) (t : Term S (Fin m))
    (tay : IsTaylor (fun x => t.eval M x)) (I : Type) :
    IsTaylor (fun x => t.eval (coordinateAlg M I) x) := by
  refine ⟨tay.1,term_idem (fun s a => funext (fun j => idem s (a j))) t,?_⟩
  intro i
  obtain ⟨l,r,hl,hr,g⟩ := tay.2.2 i
  exact ⟨l,r,hl,hr,fun x => funext (fun j => (coordinate_eval M t _ j).trans
    ((g (fun k => x k j)).trans (coordinate_eval M t _ j).symm))⟩

/-- Each coordinate records a binary term function on *all* ordered pairs.
A constant tuple thus certifies simultaneous WNU identities throughout A. -/
private def spikeTables (M : Alg S A) (p : Nat) : Set (Fin p → A × A → A) :=
  {x | ∃ t : Term S (Fin p), ∀ i (a : A × A), x i a = t.eval M (spike i a.1 a.2)}

private theorem spikeTables_symm (M : Alg S A) (p : Nat) [NeZero p] :
    SymmetricPower (coordinateAlg M (A × A)) (Fin p) (spikeTables M p) := by
  constructor
  · exact ⟨_,Term.var 0,fun _ _ => rfl⟩
  · intro s x hx
    choose t ht using hx
    exact ⟨Term.app s t,fun j a => congrArg (M.op s) (funext (fun i => ht i j a))⟩
  · rintro x ⟨t,h⟩ e
    refine ⟨t.subst (fun j => .var (e.symm j)),fun j a => ?_⟩
    rw [Term.eval_subst]
    apply (h (e j) a).trans
    apply congrArg (fun u => t.eval M u)
    funext k
    simp [Term.eval,spike,Equiv.symm_apply_eq]

/-- The finite idempotent Taylor-to-WNU implication, with an odd prime
arity available even when the input Taylor identities are binary. -/
theorem wnu_term_of_taylor [Fintype A] {M : Alg S A} (idem : M.Idem)
    (t : Term S (Fin m)) (tay : IsTaylor (fun x => t.eval M x)) :
    ∃ p : Nat, p.Prime ∧ 3 ≤ p ∧ ∃ w : Term S (Fin p), IsWNU (fun x => w.eval M x) := by
  classical
  obtain ⟨b,hb⟩ := taylor_large_diagonal (M := coordinateAlg M (A × A))
    (fun s a => funext (fun j => idem s (a j))) t (coordinate_taylor idem t tay _)
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (max (b+1) 3)
  have : NeZero p := ⟨prime.ne_zero⟩
  obtain ⟨c,w,law⟩ := hb p prime (by omega) _ (spikeTables_symm M p)
  exact ⟨p,prime,by omega,w,by omega,term_idem idem w,
    fun a d i j => (law i (a,d)).symm.trans (law j (a,d))⟩

theorem taylor_of_wnu {w : Op A m} (hw : IsWNU w) : IsTaylor w := by
  refine ⟨hw.1,hw.2.1,fun i => ?_⟩
  have h := hw.1
  let z : Fin m := ⟨0,by omega⟩
  let o : Fin m := ⟨1,by omega⟩
  have other : ∃ j : Fin m, j ≠ i := by
    by_cases e : z = i
    · exact ⟨o,by rw [← e]; simp [z,o]⟩
    · exact ⟨z,e⟩
  obtain ⟨j,ne⟩ := other
  refine ⟨spike i 1 0,spike j 1 0,by simp [spike],by simp [spike,ne.symm],fun x => ?_⟩
  have e (k : Fin m) : x ∘ spike k 1 0 = spike k (x 1) (x 0) := by
    funext l; by_cases g : l = k <;> simp [spike,g]
  rw [e,e]; exact hw.2.2 _ _ i j

theorem no_taylor_term_of_no_wnu [Fintype A] {M : Alg S A} (idem : M.Idem)
    (none : ∀ n (w : Term S (Fin n)), ¬ IsWNU (fun x => w.eval M x))
    (t : Term S (Fin m)) : ¬ IsTaylor (fun x => t.eval M x) := by
  intro h
  obtain ⟨p,_,_,w,hw⟩ := wnu_term_of_taylor idem t h
  exact none p w hw

theorem no_taylor_poly_of_no_wnu [Fintype A] {T : Template S A}
    (none : ∀ n (w : Op A n), Poly T w → ¬ IsWNU w) (f : Op A m) (hf : Poly T f) :
    ¬ IsTaylor f := by
  intro ht
  let t : Term (oneOpSig m) (Fin m) := .app () Term.var
  obtain ⟨p,_,_,w,hw⟩ := wnu_term_of_taylor (M := singleAlg f) (fun _ => ht.2.1) t ht
  have closed (u : Term (oneOpSig m) (Fin p)) : Poly T (fun x => u.eval (singleAlg f) x) := by
    induction u with
    | var j => exact poly_proj T j
    | app s _ ih => exact poly_comp hf ih
  exact none p _ (closed w) hw

end ZhukCSP
