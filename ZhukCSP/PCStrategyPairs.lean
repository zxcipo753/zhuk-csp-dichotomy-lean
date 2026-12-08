import ZhukCSP.PCRectangles
import ZhukCSP.PCStrategyFactors

namespace ZhukCSP

/-- Apply the decomposition of a subdirect product to the joint range of
coordinate homomorphisms. Pair witnesses can have different preimages. -/
theorem realize_pc_pairs {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] [Nonempty X] {M : Alg (oneOpSig m) X} {v : ∀ i, Op (B i) m}
    (hv : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i)) (bf : ∀ i, BinaryFree (singleAlg (v i)))
    (pc : ∀ i j : I, i ≠ j → PolynomiallyComplete (singleAlg (v i)) ∨ PolynomiallyComplete (singleAlg (v j)))
    {f : ∀ i, X → B i} (hom : ∀ i, AlgHom M (singleAlg (v i)) (f i))
    (onto : ∀ i, Function.Surjective (f i)) (b : ∀ i, B i)
    (pairs : ∀ i j, ∃ x, f i x = b i ∧ f j x = b j) : ∃ x, ∀ i, f i x = b i := by
  classical
  let g (x : X) (i : I) := f i x
  have cl : IsSubuniverse (singleAlg (piOp v)) (Set.range g) := by
    intro s z hz; choose x hx using hz
    exact ⟨M.op s x,funext (fun i => (hom i s x).trans (congrArg (v i) (funext (fun k => congrFun (hx k) i))))⟩
  have sd (i a) : ∃ z ∈ Set.range g, z i = a := by
    obtain ⟨x,h⟩ := onto i a; exact ⟨_,⟨x,rfl⟩,h⟩
  obtain ⟨x,eqn⟩ := (pc_subdirect_decomposition hv cf bf pc cl (Set.range_nonempty g) sd b).mpr
    (fun i j => by obtain ⟨x,h⟩ := pairs i j; exact ⟨_,⟨x,rfl⟩,h⟩)
  exact ⟨x,fun i => congrFun eqn i⟩

/-- Adjoin one exceptional output coordinate to a family of PC pins. For a
fixed candidate output, only its binary projections to the pins need testing. -/
theorem pc_pins_with_root {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] [Fintype A] [Nonempty X] {M : Alg (oneOpSig m) X}
    {v : ∀ i, Op (B i) m} {w : Op A m} (hw : SpecialWNU w) (ca : CenterFree w)
    (ba : BinaryFree (singleAlg w)) (hv : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i))
    (bf : ∀ i, BinaryFree (singleAlg (v i))) (pc : ∀ i, PolynomiallyComplete (singleAlg (v i)))
    {f : ∀ i, X → B i} (hom : ∀ i, AlgHom M (singleAlg (v i)) (f i)) (onto : ∀ i, Function.Surjective (f i))
    {g : X → A} (hg : AlgHom M (singleAlg w) g) (og : Function.Surjective g)
    (b : ∀ i, B i) (pairs : ∀ i j, ∃ x, f i x = b i ∧ f j x = b j)
    (a : A) (root : ∀ i, ∃ x, g x = a ∧ f i x = b i) : ∃ x, g x = a ∧ ∀ i, f i x = b i := by
  let T : Option I → Type | none => A | some i => B i
  let op : (i : Option I) → Op (T i) m | none => w | some i => v i
  let coord : (i : Option I) → X → T i | none => g | some i => f i
  let val : (i : Option I) → T i | none => a | some i => b i
  let : Nonempty A := ⟨a⟩
  let : (i : Option I) → Fintype (T i) := fun i => by cases i <;> dsimp [T] <;> infer_instance
  let : (i : Option I) → Nonempty (T i) := fun i => by cases i <;> dsimp [T] <;> infer_instance
  have special (i) : SpecialWNU (op i) := by cases i with | none => exact hw | some j => exact hv j
  have cfree (i) : CenterFree (op i) := by cases i with | none => exact ca | some j => exact cf j
  have bfree (i) : BinaryFree (singleAlg (op i)) := by cases i with | none => exact ba | some j => exact bf j
  have elig (i j : Option I) (ne : i ≠ j) :
      PolynomiallyComplete (singleAlg (op i)) ∨ PolynomiallyComplete (singleAlg (op j)) := by
    cases i with
    | some i => exact Or.inl (pc i)
    | none => cases j with | none => exact (ne rfl).elim | some j => exact Or.inr (pc j)
  have h (i) : AlgHom M (singleAlg (op i)) (coord i) := by cases i with | none => exact hg | some j => exact hom j
  have o (i) : Function.Surjective (coord i) := by cases i with | none => exact og | some j => exact onto j
  obtain ⟨x,hx⟩ := realize_pc_pairs special cfree bfree elig h o val (fun i j => by
    cases i with
    | none => cases j with
      | none => obtain ⟨x,hx⟩ := og a; exact ⟨x,hx,hx⟩
      | some j => exact root j
    | some i => cases j with
      | none => obtain ⟨x,h1,h2⟩ := root i; exact ⟨x,h2,h1⟩
      | some j => exact pairs i j)
  exact ⟨x,hx none,fun i => hx (some i)⟩

/-- Both nonemptiness and the PC type of the projected box follow from
pairwise witnesses, including when the family of restricted factors is empty. -/
theorem pc_factor_box_projection {I : Type} [Fintype I] {B : I → Type} [∀ i, Fintype (B i)]
    [∀ i, Nonempty (B i)] [Fintype A] [Nonempty X] {M : Alg (oneOpSig m) X}
    {v : ∀ i, Op (B i) m} {w : Op A m} (hw : SpecialWNU w) (ca : CenterFree w)
    (ba : BinaryFree (singleAlg w)) (hv : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i))
    (bf : ∀ i, BinaryFree (singleAlg (v i))) (pc : ∀ i, PolynomiallyComplete (singleAlg (v i)))
    {f : ∀ i, X → B i} (hom : ∀ i, AlgHom M (singleAlg (v i)) (f i)) (onto : ∀ i, Function.Surjective (f i))
    {g : X → A} (hg : AlgHom M (singleAlg w) g) (og : Function.Surjective g)
    (b : ∀ i, B i) (pairs : ∀ i j, ∃ x, f i x = b i ∧ f j x = b j) :
    let U := g '' {x | ∀ i, f i x = b i}
    U.Nonempty ∧ PCSubuniverse w U := by
  obtain ⟨x,hx⟩ := realize_pc_pairs hv cf bf (fun i _ _ => Or.inl (pc i)) hom onto b pairs
  refine ⟨⟨_,x,hx,rfl⟩,?_⟩
  let R (i) (a : A) (c : B i) := ∃ x, g x = a ∧ f i x = c
  have e : g '' {x | ∀ i, f i x = b i} = {a | ∀ i, R i a (b i)} := by
    ext a; constructor
    · rintro ⟨y,hy,rfl⟩ i; exact ⟨y,rfl,hy i⟩
    · intro h; obtain ⟨y,eqn,hy⟩ := pc_pins_with_root hw ca ba hv cf bf pc hom onto hg og b pairs a h
      exact ⟨y,hy,eqn⟩
  rw [e]; apply pc_finite_inter (C := fun i => {a | R i a (b i)}); intro i
  apply pc_neighbor_fiber hw (hv i) ca (cf i) (bf i) (pc i)
  · intro s a c h; choose y h1 h2 using h
    exact ⟨M.op s y,(hg s y).trans (congrArg w (funext h1)),(hom i s y).trans (congrArg (v i) (funext h2))⟩
  · exact ⟨fun a => by obtain ⟨y,hy⟩ := og a; exact ⟨_,y,hy,rfl⟩,
      fun c => by obtain ⟨y,hy⟩ := onto i c; exact ⟨_,y,rfl,hy⟩⟩

end ZhukCSP
