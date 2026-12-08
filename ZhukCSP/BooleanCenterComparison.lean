import ZhukCSP.BooleanKey
import ZhukCSP.GeometricCenters

namespace ZhukCSP.Simplified.CenterComparison

/-- The self-dual Boolean operation which is true at weights two, four
and five. It has both a negation section and a conjunction section. -/
def w (x : Fin 5 → Bool) : Bool :=
  let s := (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat
  decide (s=2 ∨ s=4 ∨ s=5)

theorem special : SpecialWNU w := by
  exact ⟨⟨by decide,by unfold Idempotent; decide,by decide⟩,by decide⟩

theorem polynomially_complete : PolynomiallyComplete (singleAlg w) := by
  apply pc_of_boolean_gates
  · let t : Term (oneOpSig 5) (Fin 1 ⊕ Bool) :=
      .app () ![.var (.inr true),.var (.inr true),.var (.inr false),.var (.inr false),.var (.inl 0)]
    exact ⟨t,by decide⟩
  · let t : Term (oneOpSig 5) (Fin 2 ⊕ Bool) :=
      .app () ![.var (.inl 0),.var (.inl 1),.var (.inr false),.var (.inr false),.var (.inr false)]
    exact ⟨t,by decide⟩

theorem preserves_unequal : Compatible (singleAlg w) (singleAlg w) (· ≠ ·) := by
  rintro ⟨⟩; exact (by decide : ∀ x y : Fin 5 → Bool, (∀ i, x i ≠ y i) → w x ≠ w y)

theorem singleton_of_miss {U : Set Bool} {b c : Bool} (hb : b ∉ U) (hc : c ∈ U) :
    ∀ a ∈ U, a=c := by
  intro a ha; cases a <;> cases b <;> cases c <;> simp_all

theorem binary_free : BinaryFree (singleAlg w) := by
  intro U ab ⟨c,hc⟩
  apply Set.eq_univ_iff_forall.mpr
  intro b; by_contra miss
  obtain ⟨_,_,_,_,t,abs⟩ := ab
  let x : Fin 2 → Bool := ![b,c]
  let y : Fin 2 → Bool := ![c,b]
  have left := abs x 0 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact hc | exact (ne rfl).elim)
  have right := abs y 1 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact hc | exact (ne rfl).elim)
  have apart := compatible_term preserves_unequal t (x := x) (y := y) (fun i => by
    fin_cases i
    · exact fun (e : b=c) => miss (e.symm ▸ hc)
    · exact fun (e : c=b) => miss (e ▸ hc))
  exact apart ((singleton_of_miss miss hc _ left).trans (singleton_of_miss miss hc _ right).symm)

theorem relational_free : CenterFree w := by
  intro U center ⟨c,hc⟩
  obtain ⟨_,B,_,_,u,R,hu,sd,comp,free,rows⟩ := center
  apply Set.eq_univ_iff_forall.mpr; intro b
  let K : Set B := {a | R b a}
  have full := (rows c).mp hc
  have cl : IsSubuniverse (singleAlg u) K := by
    intro s x h
    exact (congrArg (fun z => R z (u x)) (special.1.2.1 b)).mp (comp s (fun _ => b) x h)
  let t : Term (oneOpSig 5) (Fin 2) := .app () ![.var 0,.var 0,.var 1,.var 1,.var 1]
  have law : ∀ c b : Bool, w ![c,c,b,b,c]=b ∧ w ![b,b,c,c,c]=b := by decide
  have ab : BinaryAbsorbs (singleAlg u) K := by
    refine ⟨by decide,Set.subset_univ _,cl,fun _ _ _ => trivial,t,?_⟩
    intro x j _ hj
    let y : Fin 5 → B := ![x 0,x 0,x 1,x 1,x 1]
    have ev : t.eval (singleAlg u) x = u y := by
      apply congrArg u
      funext i
      fin_cases i <;> rfl
    change R b (t.eval (singleAlg u) x)
    rw [ev]
    fin_cases j
    · rw [← (law c b).1]; apply comp () ![c,c,b,b,c] y
      intro i; fin_cases i <;> first | exact full _ | exact hj 1 (by decide)
    · rw [← (law c b).2]; apply comp () ![b,b,c,c,c] y
      intro i; fin_cases i <;> first | exact full _ | exact hj 0 (by decide)
  exact (rows b).mpr (Set.eq_univ_iff_forall.mp (free K ab (sd.1 b)))

theorem singleton_geometric (c : Bool) : Central (singleAlg w) {c} := by
  have near : ∀ (x : Fin 5 → Bool) j c, (∀ i, i≠j → x i=c) → w x=c := by decide
  refine ⟨⟨5,by decide,Set.subset_univ _,fun _ x h => ?_,fun _ _ _ => trivial,
    .app () Term.var,fun x j _ h => near x j c h⟩,?_⟩
  · exact near x 0 c (fun i _ => h i)
  · intro b miss e
    have apart : (b,b) ∈ {p : Bool × Bool | p.1 ≠ p.2} := by
      apply generated_le (M := (singleAlg w).prod (singleAlg w)) (fun s x h => preserves_unequal s _ _ h) _ e
      rintro ⟨x,y⟩ (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact miss
      · exact Ne.symm miss
    exact apart rfl

/-- Even for eligible nontrivial PC factors the two freeness conditions
differ. In this example Theorem 43 still licenses every singleton as a
geometric central pin. -/
theorem different_center_tests : SpecialWNU w ∧ PolynomiallyComplete (singleAlg w) ∧
    BinaryFree (singleAlg w) ∧ CenterFree w ∧ ∀ c, Central (singleAlg w) {c} :=
  ⟨special,polynomially_complete,binary_free,relational_free,singleton_geometric⟩

end ZhukCSP.Simplified.CenterComparison
