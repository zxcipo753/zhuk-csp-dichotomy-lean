import ZhukCSP.PCLinearSeparation

namespace ZhukCSP

/-- Recover an attainable zero label while fixing all the PC coordinates of
a second witness. Only the individual maps to the PC factors must be onto. -/
theorem prime_zero_lifts_pc_box {I : Type} [Fintype I] {B : I → Type}
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {M : Alg (oneOpSig (m+2)) X}
    {v : ∀ i, Op (B i) (m+2)} (hv : ∀ i, SpecialWNU (v i)) (cf : ∀ i, CenterFree (v i))
    (bf : ∀ i, BinaryFree (singleAlg (v i))) (pc : ∀ i, PolynomiallyComplete (singleAlg (v i)))
    {f : ∀ i, X → B i} (hom : ∀ i, AlgHom M (singleAlg (v i)) (f i))
    (onto : ∀ i, Function.Surjective (f i)) {label : X → ZMod p}
    (linear : AlgHom M (singleAlg (sumOp (m+2))) label) (old : ∃ x, label x = 0) (hit : X) :
    ∃ x, label x = 0 ∧ ∀ i, f i x = f i hit := by
  classical
  by_cases zero : label hit = 0
  · exact ⟨hit,zero,fun _ => rfl⟩
  have rangeClosed : IsSubuniverse (singleAlg (sumOp (m+2))) (Set.range label) := by
    intro s x hx; choose u hu using hx
    exact ⟨M.op s u,(linear s u).trans (congrArg (sumOp (m+2)) (funext hu))⟩
  have all := prime_sum_subuniverse_full p m hi rangeClosed old (Set.mem_range_self hit) zero
  have labels : Function.Surjective label := Set.range_eq_univ.mp all
  let T : Option I → Type | none => ZMod p | some i => B i
  let op : (i : Option I) → Op (T i) (m+2) | none => sumOp (m+2) | some i => v i
  let coord : (i : Option I) → X → T i | none => label | some i => f i
  let : (i : Option I) → Fintype (T i) := fun i => by cases i <;> dsimp [T] <;> infer_instance
  let : (i : Option I) → Nonempty (T i) := fun i => by cases i <;> dsimp [T] <;> infer_instance
  have hw (i) : SpecialWNU (op i) := by cases i with
    | none => exact special_sum_of_idempotent m hi
    | some j => exact hv j
  have hcf (i) : CenterFree (op i) := by cases i with
    | none => exact fun _ h hn => prime_sum_absorber_full p _ hi (central_absorbing h) hn
    | some j => exact cf j
  have hbf (i) : BinaryFree (singleAlg (op i)) := by cases i with
    | none => exact fun _ h hn => prime_sum_absorber_full p _ hi ⟨2,h⟩ hn
    | some j => exact bf j
  have one (i j) (ne : i ≠ j) : PolynomiallyComplete (singleAlg (op i)) ∨
      PolynomiallyComplete (singleAlg (op j)) := by
    cases i with
    | some i => exact Or.inl (pc i)
    | none => cases j with
      | none => exact (ne rfl).elim
      | some j => exact Or.inr (pc j)
  have hh (i) : AlgHom M (singleAlg (op i)) (coord i) := by
    cases i with | none => exact linear | some j => exact hom j
  have surj (i) : Function.Surjective (coord i) := by
    cases i with | none => exact labels | some j => exact onto j
  let g (x : X) (i : Option I) : T i := coord i x
  let R := Set.range g
  have cl : IsSubuniverse (singleAlg (piOp op)) R := by
    intro s u hu; choose x hx using hu
    exact ⟨M.op s x,funext (fun i => (hh i s x).trans (congrArg (op i) (funext (fun j => congrFun (hx j) i))))⟩
  have sd (i a) : ∃ z ∈ R, z i = a := by
    obtain ⟨x,h⟩ := surj i a; exact ⟨g x,⟨x,rfl⟩,h⟩
  have pair (i) : ∃ x, label x = 0 ∧ f i x = f i hit := by
    let Q (z : ZMod p) (b : B i) := ∃ x, label x = z ∧ f i x = b
    have closed : Compatible (singleAlg (sumOp (m+2))) (singleAlg (v i)) Q := by
      intro s z b h; choose x hz hb using h
      exact ⟨M.op s x,(linear s x).trans (congrArg (sumOp (m+2)) (funext hz)),
        (hom i s x).trans (congrArg (v i) (funext hb))⟩
    have total : Subdirect Q := ⟨fun z => by obtain ⟨x,rfl⟩ := labels z; exact ⟨_,x,rfl,rfl⟩,
      fun b => by obtain ⟨x,rfl⟩ := onto i b; exact ⟨_,x,rfl,rfl⟩⟩
    exact pc_prime_pair_full p m hi (hv i) (bf i) (pc i) closed total 0 (f i hit)
  let target : (i : Option I) → T i | none => 0 | some i => f i hit
  obtain ⟨x,hx⟩ := (pc_subdirect_decomposition hw hcf hbf one cl ⟨g hit,hit,rfl⟩ sd target).mpr (by
    intro i j; cases i with
    | none => cases j with
      | none => obtain ⟨x,h⟩ := old; exact ⟨g x,⟨x,rfl⟩,h,h⟩
      | some j => obtain ⟨x,h,e⟩ := pair j; exact ⟨g x,⟨x,rfl⟩,h,e⟩
    | some i => cases j with
      | none => obtain ⟨x,h,e⟩ := pair i; exact ⟨g x,⟨x,rfl⟩,e,h⟩
      | some j => exact ⟨g hit,⟨hit,rfl⟩,rfl,rfl⟩)
  exact ⟨x,congrFun hx none,fun i => congrFun hx (some i)⟩

/-- The linear/PC intersection in 7.29 for a single prime label and a PC
subuniverse (an intersection of arbitrarily many PC congruence classes). -/
theorem prime_fiber_meets_pc [Fintype X] {w : Op X (m+2)} (hw : SpecialWNU w)
    (p : Nat) [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    {label : X → ZMod p} (hom : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) label)
    {U : Set X} (pc : PCSubuniverse w U) (ne : U.Nonempty) (zero : ∃ x, label x = 0) :
    ∃ x ∈ U, label x = 0 := by
  classical
  obtain ⟨n,θ,a,hθ,mem⟩ := pc
  obtain ⟨hit,hitU⟩ := ne
  let f (i : Fin n) : X → Quotient (θ i).toSetoid := Quotient.mk _
  let : ∀ i, Fintype (Quotient (θ i).toSetoid) := fun _ => Fintype.ofFinite _
  let : ∀ i, Nonempty (Quotient (θ i).toSetoid) := fun i => ⟨f i hit⟩
  have hh (i) : AlgHom (singleAlg w) (singleAlg ((θ i).quotAlg.op ())) (f i) := quotient_hom (θ i)
  obtain ⟨x,hx,eqn⟩ := prime_zero_lifts_pc_box p m hi
    (fun i => special_wnu_image hw (hh i) Quotient.mk_surjective) (fun i => (hθ i).2.2)
    (fun i => (hθ i).2.1) (fun i => (hθ i).1) hh (fun _ => Quotient.mk_surjective) hom zero hit
  exact ⟨x,(mem x).mpr (fun i => (θ i).trans (Quotient.exact (eqn i)) ((mem hit).mp hitU i)),hx⟩

end ZhukCSP
