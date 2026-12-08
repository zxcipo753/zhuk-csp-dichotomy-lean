import ZhukCSP.HardnessSymmetric
import ZhukCSP.LinkedQuotients
import Mathlib.GroupTheory.PGroup

namespace ZhukCSP

/-- Each coordinate line through a point of an absorbing subset of a full
power meets it in an absorbing subset of the base algebra. -/
theorem absorption_free_power [Fintype I] {M : Alg S A} (idem : M.Idem)
    (free : ∀ U : Set A, Absorbing M U Set.univ → U.Nonempty → U = Set.univ)
    {B : Set (I → A)} (ab : Absorbing (coordinateAlg M I) B Set.univ) (ne : B.Nonempty) :
    B = Set.univ := by
  classical
  apply Set.eq_univ_iff_forall.mpr
  intro y
  have extend (J : Finset I) : ∃ x ∈ B, ∀ j ∈ J, x j = y j := by
    induction J using Finset.induction_on with
    | empty => exact ⟨ne.choose,ne.choose_spec,by simp⟩
    | insert j J hj ih =>
      obtain ⟨x,hx,agree⟩ := ih
      let f (a : A) := Function.update x j a
      have hom : AlgHom M (coordinateAlg M I) f := by
        intro s u; funext l
        by_cases e : l = j
        · subst l; simp [f,coordinateAlg,Function.comp_def]
        · simpa [f,coordinateAlg,Function.comp_def,Function.update_of_ne e] using (idem s (x l)).symm
      obtain ⟨k,hk⟩ := ab
      have full := free (f ⁻¹' B) ⟨k,preimage_absorbs hom hk⟩
        ⟨x j,by simpa [f] using hx⟩
      refine ⟨f (y j),show y j ∈ f ⁻¹' B from full.symm ▸ Set.mem_univ _,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [f]
      · simpa [f,Function.update_of_ne (show l ≠ j from fun e => hj (e ▸ hl))] using agree l hl
  obtain ⟨x,hx,g⟩ := extend Finset.univ
  exact (funext (fun j => g j (Finset.mem_univ j))) ▸ hx

private theorem constant_of_card {M : Alg S A} {p : Nat} (hp : p.Prime)
    {R : Set (Fin p → A)} (H : SymmetricPower M (Fin p) R) (nd : ¬p ∣ Nat.card R) :
    ∃ a, (fun _ => a) ∈ R := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let G := Multiplicative (Fin p)
  let : MulAction G R := {
    smul := fun g x => ⟨x.val ∘ Equiv.addRight g.toAdd,H.perm _ x.property _⟩
    one_smul := fun x => Subtype.ext (funext (fun j => by change x.val (j+0) = _; rw [add_zero]))
    mul_smul := fun g h x => Subtype.ext (funext (fun j => by
      change x.val (j+(g.toAdd+h.toAdd)) = x.val ((j+g.toAdd)+h.toAdd)
      rw [add_assoc])) }
  have hg : IsPGroup p G := IsPGroup.of_card (n := 1) (by
    change Nat.card (Fin p) = _; simp)
  obtain ⟨x,hx⟩ := hg.nonempty_fixed_point_of_prime_not_dvd_card R nd
  have fixed (j : Fin p) := congrFun (congrArg Subtype.val (hx (Multiplicative.ofAdd j))) 0
  refine ⟨x.val 0,?_⟩
  convert x.property using 1
  funext j
  simpa using (show x.val (0+j) = x.val 0 from fixed j).symm

namespace SymmetricPower

/-- For a simple absorption-free algebra, extend a full coordinate projection
until it determines the entire tuple. Its size is then a power of |A|. -/
theorem simple_constant [Fintype A] [Nonempty A] {M : Alg S A} (idem : M.Idem)
    (t : Term S (Fin m)) (tay : IsTaylor (fun x => t.eval M x)) (simple : IsSimpleAlg M)
    (free : ∀ U : Set A, Absorbing M U Set.univ → U.Nonempty → U = Set.univ)
    {p : Nat} (hp : p.Prime) (size : Fintype.card A < p)
    {R : Set (Fin p → A)} (H : SymmetricPower M (Fin p) R)
    (onto : ∀ i a, ∃ x ∈ R, x i = a) : ∃ a, (fun _ => a) ∈ R := by
  classical
  let full (J : Finset (Fin p)) := Function.Surjective (fun x : R => fun j : J => x.val j)
  obtain ⟨J,_,hm⟩ := Finite.exists_le_maximal (p := full)
    (show full ∅ from fun _ => ⟨⟨_,H.ne.choose_spec⟩,funext (fun j => (Finset.notMem_empty _ j.2).elim)⟩)
  let res (x : R) := fun j : J => x.val j
  have det (z : Fin p) (hz : z ∉ J) (x y : R) (eqn : res x = res y) : x.val z = y.val z := by
    let E (a : A) (u : J → A) := ∃ x : R, x.val z = a ∧ res x = u
    have sd : Subdirect E := ⟨fun a => by
      obtain ⟨v,hv,e⟩ := onto z a; exact ⟨_,⟨v,hv⟩,e,rfl⟩,
      fun u => by obtain ⟨v,e⟩ := hm.1 u; exact ⟨_,v,rfl,e⟩⟩
    have compat : Compatible M (coordinateAlg M J) E := by
      intro s u v h; choose w hw hv using h
      exact ⟨⟨_,H.closed s _ (fun i => (w i).property)⟩,congrArg (M.op s) (funext hw),
        funext (fun j => congrArg (M.op s) (funext (fun i => congrFun (hv i) j)))⟩
    rcases simple (linkedCongruence compat sd) with eqc | all
    · exact eqc _ _ ⟨0,res y,⟨x,rfl,eqn⟩,⟨y,rfl,rfl⟩⟩
    have link : Linked E := by
      intro a b
      obtain ⟨n,hn⟩ := all a b
      induction n generalizing a b with
      | zero => exact .single hn
      | succ n ih => obtain ⟨c,h,g⟩ := hn; exact (ih _ _ h).trans (ih _ _ (overlap_symm n g))
    have tot : ∀ a u, E a u := by
      by_contra bad
      rcases barto_kozik_absorption idem (fun s a => funext (fun j => idem s (a j)))
        t tay compat sd link bad with ⟨U,un,pr,ab⟩ | ⟨U,un,pr,ab⟩
      · exact pr (free U ab un)
      · exact pr (absorption_free_power idem free ab un)
    have grow : full (insert z J) := by
      intro v
      obtain ⟨w,hw,he⟩ := tot (v ⟨z,by simp⟩) (fun j => v ⟨j,Finset.mem_insert_of_mem j.2⟩)
      refine ⟨w,funext (fun ⟨j,hj⟩ => ?_)⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw
      · exact congrFun he ⟨j,hj⟩
    exact (hz (hm.2 grow (Finset.subset_insert _ _) (Finset.mem_insert_self ..))).elim
  have inj : Function.Injective res := by
    intro x y h; apply Subtype.ext; funext j
    by_cases hj : j ∈ J
    · exact congrFun h ⟨j,hj⟩
    · exact det j hj x y h
  apply constant_of_card hp H
  rw [Nat.card_congr (Equiv.ofBijective res ⟨inj,hm.1⟩),Nat.card_fun,Nat.card_eq_fintype_card]
  exact fun h => (Nat.not_dvd_of_pos_of_lt Fintype.card_pos size) (hp.dvd_of_dvd_pow h)

end SymmetricPower
end ZhukCSP
