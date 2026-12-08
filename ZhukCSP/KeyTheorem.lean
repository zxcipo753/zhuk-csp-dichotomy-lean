import ZhukCSP.Central
import ZhukCSP.PolyComplete
import ZhukCSP.Affine
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite

namespace ZhukCSP

def IsSimpleAlg (M : Alg S A) := ∀ θ : Congruence M, (∀ a b, θ.r a b → a = b) ∨ ∀ a b, θ.r a b

def Congruence.pull {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    (θ : Congruence N) : Congruence M where
  toSetoid := Setoid.comap f θ.toSetoid
  compat s x y h := by
    change θ.r (f (M.op s x)) (f (M.op s y))
    rw [hf,hf]; exact θ.compat s _ _ h

def kernelCongruence {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f) :
    Congruence M where
  toSetoid := Setoid.ker f
  compat s x y h := (hf s x).trans ((congrArg (N.op s) (funext h)).trans (hf s y).symm)

noncomputable def kernelEquiv {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    (onto : Function.Surjective f) : Quotient (kernelCongruence hf).toSetoid ≃ B :=
  Setoid.quotientKerEquivOfSurjective f onto

theorem kernelEquiv_hom {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    (onto : Function.Surjective f) :
    AlgHom (kernelCongruence hf).quotAlg N (kernelEquiv hf onto) := by
  intro s x
  change f (M.op s (fun i => (x i).out)) = _
  rw [hf]
  apply congrArg (N.op s); funext i
  exact congrArg (kernelEquiv hf onto) (Quotient.out_eq (x i))

/-- A finite non-singleton algebra has a nontrivial simple quotient. Maximality is
among proper compatible equivalences, ordered by inclusion of pairs. -/
theorem exists_simple_quotient [Fintype A] [Nontrivial A] (M : Alg S A) :
    ∃ θ : Congruence M, Nontrivial (Quotient θ.toSetoid) ∧ IsSimpleAlg θ.quotAlg := by
  classical
  let P (r : Set (A × A)) := ∃ θ : Congruence M, r = {p | θ.r p.1 p.2} ∧ r ≠ Set.univ
  let eqC : Congruence M := { toSetoid := ⊥, compat := fun s _ _ h => congrArg (M.op s) (funext h) }
  have h0 : P {p | eqC.r p.1 p.2} := by
    refine ⟨eqC,rfl,fun h => ?_⟩
    obtain ⟨a,b,hab⟩ := exists_pair_ne A
    exact hab (show (a,b) ∈ {p : A × A | eqC.r p.1 p.2} from h.symm ▸ Set.mem_univ _)
  obtain ⟨_,_,hm⟩ := Finite.exists_le_maximal h0
  obtain ⟨θ,rfl,hp⟩ := hm.1
  have hn : Nontrivial (Quotient θ.toSetoid) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.mp h
    apply hp; apply Set.eq_univ_iff_forall.mpr; rintro ⟨a,b⟩
    exact Quotient.exact (Subsingleton.elim (Quotient.mk θ.toSetoid a) (Quotient.mk θ.toSetoid b))
  refine ⟨θ,hn,fun ψ => ?_⟩
  by_cases full : ∀ a b, ψ.r a b
  · exact Or.inr full
  · left
    let ρ := ψ.pull (quotient_hom θ)
    have hρ : P {p | ρ.r p.1 p.2} := by
      refine ⟨ρ,rfl,fun he => full ?_⟩
      intro a b
      induction a using Quotient.inductionOn with | _ a =>
        induction b using Quotient.inductionOn with | _ b =>
          exact (show (a,b) ∈ {p : A × A | ρ.r p.1 p.2} from he.symm ▸ Set.mem_univ _)
    have incl : {p : A × A | θ.r p.1 p.2} ⊆ {p | ρ.r p.1 p.2} := by
      rintro ⟨a,b⟩ h
      change ψ.r (Quotient.mk _ a) (Quotient.mk _ b)
      rw [Quotient.sound h]
    have back := hm.2 hρ incl
    intro a b
    induction a using Quotient.inductionOn with | _ a =>
      induction b using Quotient.inductionOn with | _ b =>
        exact fun hab => Quotient.sound (back (show (a,b) ∈ {p : A × A | ρ.r p.1 p.2} from hab))

def PrimeAffineFactor (w : Op A m) := ∃ (p : Nat) (_ : p.Prime) (f : A → ZMod p),
  Function.Surjective f ∧ ∀ x : Tuple A m, f (w x) = ∑ i, f (x i)

def PCFactor (w : Op A m) := ∃ (B : Type) (_ : Fintype B) (_ : Nontrivial B) (v : Op B m)
  (f : A → B), Function.Surjective f ∧ AlgHom (singleAlg w) (singleAlg v) f ∧
    PolynomiallyComplete (singleAlg v)

def FourTypes [Finite A] (w : Op A m) :=
  (∃ U : Set A, U.Nonempty ∧ U ≠ Set.univ ∧ BinaryAbsorbs (singleAlg w) U) ∨
  (∃ U : Set A, U.Nonempty ∧ U ≠ Set.univ ∧ IsCentral w U) ∨ PCFactor w ∨ PrimeAffineFactor w

theorem fourTypes_lift [Finite A] [Finite B] {w : Op A m} {v : Op B m} (hw : SpecialWNU w)
    {f : A → B} (hf : AlgHom (singleAlg w) (singleAlg v) f) (onto : Function.Surjective f)
    (h : FourTypes v) : FourTypes w := by
  have liftU (U : Set B) (ne : U.Nonempty) (pr : U ≠ Set.univ) :
      (f ⁻¹' U).Nonempty ∧ f ⁻¹' U ≠ Set.univ := by
    obtain ⟨b,hb⟩ := ne; obtain ⟨a,ha⟩ := onto b
    refine ⟨⟨a,by simpa only [Set.mem_preimage,ha] using hb⟩,fun e => pr ?_⟩
    apply Set.eq_univ_iff_forall.mpr
    intro c; obtain ⟨z,rfl⟩ := onto c
    exact (show z ∈ f ⁻¹' U from e.symm ▸ Set.mem_univ _)
  rcases h with ⟨U,ne,pr,hU⟩ | ⟨U,ne,pr,hU⟩ | ⟨C,_,_,u,g,hg,hg',pc⟩ | ⟨p,hp,g,hg,he⟩
  · exact Or.inl ⟨_,(liftU U ne pr).1,(liftU U ne pr).2,preimage_absorbs hf hU⟩
  · exact Or.inr (Or.inl ⟨_,(liftU U ne pr).1,(liftU U ne pr).2,central_preimage hw hf onto hU⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨C,inferInstance,inferInstance,u,g ∘ f,hg.comp onto,
      fun s x => (congrArg g (hf s x)).trans (hg' s _),pc⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨p,hp,g ∘ f,hg.comp onto,
      fun x => (congrArg g (hf () x)).trans (he _)⟩))

theorem fourTypes_reduce_to_simple [Fintype A] [Nontrivial A] {w : Op A m} (hw : SpecialWNU w) :
    ∃ θ : Congruence (singleAlg w), Nontrivial (Quotient θ.toSetoid) ∧ IsSimpleAlg θ.quotAlg ∧
      SpecialWNU (θ.quotAlg.op ()) ∧ (FourTypes (θ.quotAlg.op ()) → FourTypes w) := by
  obtain ⟨θ,hn,hs⟩ := exists_simple_quotient (singleAlg w)
  have hf : AlgHom (singleAlg w) (singleAlg (θ.quotAlg.op ())) (Quotient.mk θ.toSetoid) :=
    fun s x => quotient_hom θ s x
  exact ⟨θ,hn,hs,special_wnu_image hw hf Quotient.mk_surjective,
    fourTypes_lift hw hf Quotient.mk_surjective⟩

theorem fourTypes_of_pc [Fintype A] [Nontrivial A] {w : Op A m}
    (pc : PolynomiallyComplete (singleAlg w)) : FourTypes w :=
  Or.inr (Or.inr (Or.inl ⟨A,inferInstance,inferInstance,w,id,Function.surjective_id,fun _ _ => rfl,pc⟩))

/-- The order and central-relation cases use a proper compatible full fiber. -/
theorem fourTypes_of_cross [Fintype A] [Nonempty A] {w : Op A m} (hw : SpecialWNU w)
    {I : Type} [Fintype I] [Nonempty I] {R : A → (I → A) → Prop}
    (hr : Compatible (singleAlg w) (singleAlg (piOp fun _ : I => w)) R)
    (sd : Subdirect R) (fullRow : ∃ a, ∀ b, R a b) (missing : ¬ ∀ a b, R a b) :
    FourTypes w := by
  classical
  by_cases hf : BinaryFree (singleAlg w)
  · right; left
    refine ⟨{a | ∀ b, R a b},fullRow,fun e => missing (fun a => ?_),hw,I → A,inferInstance,
      inferInstance,piOp (fun _ => w),R,special_wnu_pi (fun _ => hw),sd,hr,
      binaryFree_pi (fun _ => hw.1.2.1) (fun _ => hf),fun _ => Iff.rfl⟩
    exact (show a ∈ {a | ∀ b, R a b} from e.symm ▸ Set.mem_univ _)
  · unfold BinaryFree at hf; push Not at hf
    obtain ⟨U,hu,ne,pr⟩ := hf; exact Or.inl ⟨U,ne,pr,hu⟩

theorem fourTypes_of_order [Fintype A] [Nontrivial A] [PartialOrder A] [OrderBot A]
    {w : Op A m} (hw : SpecialWNU w) (mon : Monotone w) : FourTypes w := by
  apply fourTypes_of_cross hw (I := Unit) (R := fun a f => a ≤ f ())
  · exact fun _ _ _ h => mon h
  · exact ⟨fun a => ⟨fun _ => a,le_rfl⟩,fun b => ⟨b (),le_rfl⟩⟩
  · exact ⟨⊥,fun _ => bot_le⟩
  · obtain ⟨a,b,ne⟩ := exists_pair_ne A
    exact fun h => ne (le_antisymm (h a (fun _ => b)) (h b (fun _ => a)))

/-- The affine Rosenberg case without simplicity of the original carrier. -/
theorem primeAffineFactor_of_parallelogram [Fintype A] [Nontrivial A] [AddCommGroup A]
    {w : Op A m} (hw : SpecialWNU w) (hp : Preserves w parallelogram) : PrimeAffineFactor w := by
  classical
  obtain h | ⟨H,hH,_⟩ := eq_top_or_exists_le_coatom (⊥ : AddSubgroup A)
  · exact (bot_ne_top h).elim
  · have : IsSimpleAddGroup (A ⧸ H) := AddGroup.isSimpleAddGroup_of_isCoatom hH
    let q := QuotientAddGroup.mk' H
    let e := (zmodAddCyclicAddEquiv (G := A ⧸ H) inferInstance).symm
    refine ⟨Nat.card (A ⧸ H),IsSimpleAddGroup.prime_card,e ∘ q,e.surjective.comp (QuotientAddGroup.mk'_surjective H),?_⟩
    intro x
    simp only [Function.comp_apply,special_affine_is_sum hw hp,map_sum]

/-- Any proper higher-arity compatible relation containing a cross with a central
element gives one of the first two structural alternatives. -/
theorem fourTypes_of_central_relation [Fintype A] {w : Op A m} (hw : SpecialWNU w)
    {n : Nat} {R : Rel A (n+2)} (compat : Preserves w R) (c : A)
    (cross : ∀ x, (∃ i, x i = c) → R x) (proper : ∃ x, ¬ R x) : FourTypes w := by
  have : Nonempty A := ⟨c⟩
  apply fourTypes_of_cross hw (I := Fin (n+1)) (R := fun a f => R (Fin.cons a f))
  · intro s x y h
    have he := compat (fun j => Fin.cons (x j) (y j)) h
    convert he using 1
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  · exact ⟨fun a => ⟨fun _ => c,cross _ ⟨Fin.succ 0,rfl⟩⟩,fun f => ⟨c,cross _ ⟨0,rfl⟩⟩⟩
  · exact ⟨c,fun f => cross _ ⟨0,rfl⟩⟩
  · rintro h; obtain ⟨x,hx⟩ := proper
    exact hx (by simpa using h (x 0) (Fin.tail x))

theorem primeAffineFactor_arity {w : Op A m} (hw : IsWNU w) (h : PrimeAffineFactor w) :
    ∃ p : Nat, p.Prime ∧ p ∣ m-1 := by
  obtain ⟨p,hp,f,surj,eqn⟩ := h
  obtain ⟨a,ha⟩ := surj 1
  have he := eqn (fun _ => a)
  rw [hw.2.1 a] at he
  simp only [ha,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
  refine ⟨p,hp,(ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_sub (by have := hw.1; omega : 1 ≤ m),Nat.cast_one,← he,sub_self]

end ZhukCSP
