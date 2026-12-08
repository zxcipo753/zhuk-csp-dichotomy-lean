import ZhukCSP.Absorption
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Fintype.Pigeonhole

namespace ZhukCSP

/-- A single positive exponent makes every map in a finite family idempotent. -/
theorem common_idempotent_iterate [Fintype A] [Fintype I] (f : I → A → A) :
    ∃ n > 0, ∀ i a, (f i)^[n] ((f i)^[n] a) = (f i)^[n] a := by
  classical
  let F (n : Nat) := fun i => (f i)^[n]
  obtain ⟨p,q,hpq,he⟩ : ∃ p q, p < q ∧ F p = F q := by
    obtain ⟨i,j,hij,hne⟩ : ∃ i j, F i = F j ∧ i ≠ j := by
      simpa [Function.Injective] using not_injective_infinite_finite F
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_,_,h,hij⟩
    · exact ⟨_,_,h,hij.symm⟩
  let d := q-p
  have hd : 0 < d := Nat.sub_pos_of_lt hpq
  have shift (k : Nat) (hk : p ≤ k) : F (k+d) = F k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    funext i x
    change (f i)^[p+r+d] x = (f i)^[p+r] x
    rw [show p+r+d = r+q by dsimp [d]; omega,Nat.add_comm p r]
    simp only [Function.iterate_add_apply]
    rw [show (f i)^[q] = (f i)^[p] from congrFun he.symm i]
  let n := (p+1)*d
  have hn : p+1 ≤ n := Nat.le_mul_of_pos_right _ hd
  have rep (l : Nat) : F (n+l*d) = F n := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,← Nat.add_assoc,shift _ (by omega),ih]
  refine ⟨n,by omega,fun i a => ?_⟩
  rw [← Function.iterate_add_apply]
  exact congrFun (congrFun (rep (p+1)) i) a

private def raised (i : X) [DecidableEq X] (a b : A) (j : X) := if j = i then b else a

private theorem wnu_layers (w : Op A m) (hw : IsWNU w) (i₀ : Fin m) (n : Nat) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (t : Term (oneOpSig m) X),
      Fintype.card X = m^n ∧ ∀ i a b, t.eval (singleAlg w) (raised i a b) =
        (fun y => w (spike i₀ a y))^[n] b := by
  classical
  have idm : (singleAlg w).Idem := fun _ => hw.2.1
  induction n with
  | zero => exact ⟨Unit,inferInstance,inferInstance,.var (),by simp,by rintro ⟨⟩ a b; rfl⟩
  | succ n ih =>
    obtain ⟨X,_,_,t,hcard,ht⟩ := ih
    let outer : Term (oneOpSig m) (Fin m) := .app () Term.var
    refine ⟨Fin m × X,inferInstance,inferInstance,outer.tensor t,by simp [hcard,pow_succ,Nat.mul_comm],?_⟩
    rintro ⟨i,j⟩ a b
    rw [Term.eval_tensor,Function.iterate_succ_apply']
    change w _ = w _
    apply Eq.trans _ (hw.2.2 a _ i i₀)
    apply congrArg w
    funext l
    change t.eval (singleAlg w) (fun k => raised (i,j) a b (l,k)) = spike i a _ l
    by_cases h : l = i
    · subst l
      rw [show spike i a ((fun y => w (spike i₀ a y))^[n] b) i = _ from ite_eq_left rfl]
      convert ht j a b using 2
      funext k; by_cases e : k = j <;> simp [raised,e]
    · rw [show spike i a ((fun y => w (spike i₀ a y))^[n] b) l = a from ite_eq_right h]
      convert term_idem idm t a using 2
      funext k; exact ite_eq_right (fun e => h (congrArg Prod.fst e))

theorem special_wnu_term [Fintype A] {w : Op A m} (hw : IsWNU w) :
    ∃ (k : Nat) (t : Term (oneOpSig m) (Fin k)), SpecialWNU (fun x => t.eval (singleAlg w) x) := by
  classical
  have hm := hw.1
  let i₀ : Fin m := ⟨0,by omega⟩
  let d (a b : A) := w (spike i₀ a b)
  obtain ⟨n,hn,hid⟩ := common_idempotent_iterate d
  obtain ⟨X,_,_,t,hcard,ht⟩ := wnu_layers w hw i₀ n
  let e := Fintype.equivFin X
  let u := t.subst (fun j => .var (e j))
  have ev (i : Fin (Fintype.card X)) (a b : A) :
      u.eval (singleAlg w) (spike i a b) = (d a)^[n] b := by
    rw [show u.eval (singleAlg w) (spike i a b) = t.eval (singleAlg w) (raised (e.symm i) a b) by
      simp only [u,Term.eval_subst,Term.eval]
      apply congrArg (fun x => t.eval (singleAlg w) x)
      funext l; simp [spike,raised,e.eq_symm_apply]]
    exact ht _ _ _
  refine ⟨_,u,⟨?_,fun a => term_idem (M := singleAlg w) (fun _ => hw.2.1) u a,
    fun a b i j => (ev i a b).trans (ev j a b).symm⟩,?_⟩
  · rw [hcard]; exact Nat.one_lt_pow (by omega) (by omega)
  · intro a b i
    change u.eval _ (spike i a (u.eval _ (spike i a b))) = u.eval _ (spike i a b)
    rw [ev,ev,hid]

theorem special_wnu_polymorphism [Fintype A] {T : Template S A} {w : Op A m}
    (hp : Poly T w) (hw : IsWNU w) : ∃ (k : Nat) (v : Op A k), Poly T v ∧ SpecialWNU v := by
  obtain ⟨k,t,h⟩ := special_wnu_term hw
  refine ⟨k,_,?_,h⟩
  clear h
  induction t with
  | var i => exact poly_proj T i
  | app s ts ih => exact poly_comp hp ih

end ZhukCSP
