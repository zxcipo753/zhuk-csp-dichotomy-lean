import ZhukCSP.KeyTheorem
import ZhukCSP.BooleanGadgets

namespace ZhukCSP

private theorem poly_neg {M : Alg S Bool} (h : UnaryPolynomial M Bool.not)
    {f : Op Bool n} (hf : IsPolynomial M f) : IsPolynomial M (fun x => !(f x)) :=
  polynomial_comp (g := fun _ => f) h (fun _ => hf)

private theorem poly_and {M : Alg S Bool} (h : BinaryPolynomial M Bool.and)
    {f g : Op Bool n} (hf : IsPolynomial M f) (hg : IsPolynomial M g) :
    IsPolynomial M (fun x => f x && g x) :=
  polynomial_comp (g := ![f,g]) h (by intro i; fin_cases i <;> assumption)

/-- Shannon expansion compiles every Boolean truth table from negation, meet and parameters. -/
theorem pc_of_boolean_gates {M : Alg S Bool} (neg : UnaryPolynomial M Bool.not)
    (meet' : BinaryPolynomial M Bool.and) : PolynomiallyComplete M := by
  intro k
  induction k with
  | zero =>
    intro f; exact ⟨.var (.inr (f Fin.elim0)),fun x => congrArg f (Subsingleton.elim _ _)⟩
  | succ k ih =>
    intro f
    let t := fun x : Tuple Bool k => f (Fin.cons true x)
    let e := fun x : Tuple Bool k => f (Fin.cons false x)
    have tail (g : Op Bool k) : IsPolynomial M (fun x => g (Fin.tail x)) :=
      polynomial_comp (ih g) (fun i => polynomial_proj M i.succ)
    let v : Op Bool (k+1) := fun x => x 0
    have hv : IsPolynomial M v := polynomial_proj M 0
    have p := poly_neg neg (poly_and meet' (poly_neg neg (poly_and meet' hv (tail t)))
      (poly_neg neg (poly_and meet' (poly_neg neg hv) (tail e))))
    obtain ⟨t',ht⟩ := p
    refine ⟨t',fun x => (ht x).trans ?_⟩
    symm
    change f x = !(!(x 0 && f (Fin.cons true (Fin.tail x))) && !(!(x 0) && f (Fin.cons false (Fin.tail x))))
    cases h : x 0 <;> simp [← h,Fin.cons_self_tail] <;> simp [h]

theorem negation_of_nonmonotone {w : Op Bool m} (h : ¬ Monotone w) :
    UnaryPolynomial (singleAlg w) Bool.not := by
  classical
  change ¬ ∀ ⦃x y⦄, x ≤ y → w x ≤ w y at h
  push Not at h
  obtain ⟨x,y,hxy,bad⟩ := h
  have vals : w x = true ∧ w y = false := by
    cases hx : w x <;> cases hy : w y <;> simp_all
    exact (by decide : ¬ true < false) bad
  let g (i : Fin m) (a : Tuple Bool 1) := if a 0 then y i else x i
  have hg (i : Fin m) : IsPolynomial (singleAlg w) (g i) := by
    have le := hxy i
    cases hx : x i <;> cases hy : y i
    · simpa [g,hx,hy] using polynomial_const (singleAlg w) false 1
    · simpa [g,hx,hy] using polynomial_proj (singleAlg w) (0 : Fin 1)
    · exact ((by decide : ¬ true ≤ false) (hx ▸ hy ▸ le)).elim
    · simpa [g,hx,hy] using polynomial_const (singleAlg w) true 1
  have poly := polynomial_comp (polynomial_basic (singleAlg w) ()) hg
  convert poly using 1
  funext a; cases ha : a 0 <;> simp [singleAlg,g,ha,vals]

def boolResidue (a : Bool) : ZMod 2 := if a then 1 else 0

private theorem flip_poly {M : Alg S Bool} (neg : UnaryPolynomial M Bool.not) (s : Bool)
    {g : Op Bool n} (pg : IsPolynomial M g) : IsPolynomial M (fun x => g x ^^ s) := by
  cases s <;> simp
  · exact pg
  · exact poly_neg neg pg

/-- A binary table of odd weight becomes meet after complementing inputs and output. -/
theorem binary_affine_or_pc {M : Alg S Bool} (neg : UnaryPolynomial M Bool.not)
    {f : Bool → Bool → Bool} (poly : BinaryPolynomial M f) :
    boolResidue (f false false) + boolResidue (f true true) =
      boolResidue (f false true) + boolResidue (f true false) ∨ PolynomiallyComplete M := by
  have tables : ∀ g : Bool → Bool → Bool,
      boolResidue (g false false) + boolResidue (g true true) =
        boolResidue (g false true) + boolResidue (g true false) ∨
      ∃ a b c : Bool, ∀ x y, (g (x ^^ a) (y ^^ b) ^^ c) = (x && y) := by decide
  rcases tables f with h | ⟨a,b,c,h⟩
  · exact Or.inl h
  · apply Or.inr; apply pc_of_boolean_gates neg
    let gs : Fin 2 → Op Bool 2 := ![fun x => x 0 ^^ a,fun x => x 1 ^^ b]
    have hgs (i : Fin 2) : IsPolynomial M (gs i) := by
      fin_cases i
      · exact flip_poly neg a (polynomial_proj M 0)
      · exact flip_poly neg b (polynomial_proj M 1)
    have hp := flip_poly neg c (polynomial_comp poly hgs)
    convert hp using 1
    funext x; exact (h _ _).symm

/-- The complete Boolean case of the four-type theorem, for every arity. If the
polynomial clone contains negation but fails completeness, binary minors force
finite additivity on disjoint supports. WNU makes all singleton weights equal. -/
theorem fourTypes_boolean {w : Op Bool m} (hw : SpecialWNU w) : FourTypes w := by
  classical
  by_cases mon : Monotone w
  · exact fourTypes_of_order hw mon
  by_cases pc : PolynomiallyComplete (singleAlg w)
  · exact fourTypes_of_pc pc
  have neg := negation_of_nonmonotone mon
  let weight (U : Finset (Fin m)) := boolResidue (w (bits U))
  have zero : weight ∅ = 0 := by
    change boolResidue (w (bits ∅)) = 0
    have he : bits (∅ : Finset (Fin m)) = fun _ => false := by funext j; simp [bits]
    rw [he,hw.1.2.1]; rfl
  have add (U : Finset (Fin m)) (i : Fin m) (hi : i ∉ U) : weight (insert i U) = weight U + weight {i} := by
    let g (j : Fin m) (x : Tuple Bool 2) := if j = i then x 0 else if j ∈ U then x 1 else false
    have pg (j : Fin m) : IsPolynomial (singleAlg w) (g j) := by
      by_cases he : j = i
      · simpa [g,he] using polynomial_proj (singleAlg w) (0 : Fin 2)
      · by_cases hu : j ∈ U
        · simpa [g,he,hu] using polynomial_proj (singleAlg w) (1 : Fin 2)
        · simpa [g,he,hu] using polynomial_const (singleAlg w) false 2
    let f (a b : Bool) := w (fun j => g j ![a,b])
    have pf : BinaryPolynomial (singleAlg w) f := by
      have p := polynomial_comp (polynomial_basic (singleAlg w) ()) pg
      convert p using 1
      funext x; apply congrArg w; funext j; rfl
    have h := (binary_affine_or_pc neg pf).resolve_right pc
    have eval (a b : Bool) : f a b = w (bits ((if a then {i} else ∅) ∪ (if b then U else ∅))) := by
      apply congrArg w; funext j
      by_cases e : j = i
      · subst j; cases a <;> cases b <;> simp [bits,g,hi]
      · cases a <;> cases b <;> simp [bits,g,e]
    simp only [eval,Bool.false_eq_true,ite_false,ite_true,Finset.empty_union,Finset.union_empty,Finset.singleton_union] at h
    change weight ∅ + weight (insert i U) = weight U + weight {i} at h
    simpa only [zero,zero_add] using h
  let first : Fin m := ⟨0,by have := hw.1.1; omega⟩
  have same (i : Fin m) : weight {i} = weight {first} := by
    have sp (j : Fin m) : bits {j} = spike j false true := by funext l; by_cases e : l=j <;> simp [bits,spike,e]
    exact congrArg boolResidue ((congrArg w (sp i)).trans ((hw.1.2.2 false true i first).trans (congrArg w (sp first)).symm))
  have sum (U : Finset (Fin m)) : weight U = ∑ _ ∈ U, weight {first} := by
    induction U using Finset.induction_on with
    | empty => simpa using zero
    | insert i U hi ih => rw [add U i hi,Finset.sum_insert hi,ih,same i,add_comm]
  have ones : weight Finset.univ = 1 := by
    have he : bits (Finset.univ : Finset (Fin m)) = fun _ => true := by funext j; simp [bits]
    change boolResidue (w _) = 1; rw [he,hw.1.2.1]; rfl
  have unit : weight {first} = 1 := by
    have h := sum Finset.univ
    cases he : w (bits {first}) with
    | true => exact congrArg boolResidue he
    | false =>
      have z : weight {first} = 0 := congrArg boolResidue he
      simp [z,ones] at h
  right; right; right
  refine ⟨2,Nat.prime_two,boolResidue,?_,?_⟩
  · intro a; fin_cases a <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩
  · intro x; let U := Finset.univ.filter (fun i => x i = true)
    have he : bits U = x := by funext i; cases e : x i <;> simp [U,bits,e]
    change boolResidue (w x) = _
    calc
      _ = weight U := congrArg (fun z => boolResidue (w z)) he.symm
      _ = ∑ i ∈ U, (1 : ZMod 2) := by rw [sum U,unit]
      _ = ∑ i, boolResidue (x i) := by simp [U,boolResidue]

/-- This idempotent operation accepts Hamming weights two and four. Pinning two
ones and a zero realizes negation. Its one-exception minor realizes conjunction. -/
def weightTwoOrFour (x : Tuple Bool 4) : Bool :=
  let s := (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat
  decide (s = 2 ∨ s = 4)

theorem pc_wnu_witness : SpecialWNU weightTwoOrFour ∧ PolynomiallyComplete (singleAlg weightTwoOrFour) := by
  refine ⟨⟨⟨by decide,by unfold Idempotent; decide,by decide⟩,by decide⟩,?_⟩
  apply pc_of_boolean_gates
  · let t : Term (oneOpSig 4) (Fin 1 ⊕ Bool) :=
      .app () ![.var (.inr true),.var (.inr true),.var (.inr false),.var (.inl 0)]
    exact ⟨t,by decide⟩
  · let t : Term (oneOpSig 4) (Fin 2 ⊕ Bool) :=
      .app () ![.var (.inl 0),.var (.inl 0),.var (.inl 0),.var (.inl 1)]
    exact ⟨t,by decide⟩

end ZhukCSP
