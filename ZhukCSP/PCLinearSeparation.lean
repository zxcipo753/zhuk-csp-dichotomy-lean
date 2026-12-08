import ZhukCSP.PCRectangles
import ZhukCSP.PrimeFibers
import Mathlib.Tactic.FinCases

namespace ZhukCSP

/-- A compatible Mal'tsev operation on a polynomially complete algebra forces
its carrier to be a singleton, provided it is inhabited. The two displayed
parallelograms would otherwise permit a polynomial to break its own graph. -/
theorem pc_maltsev_subsingleton {M : Alg S A} (pc : PolynomiallyComplete M)
    (h : A → A → A → A) (left : ∀ a b, h a b b = a) (right : ∀ a b, h a a b = b)
    (comm : ∀ s x y z, h (M.op s x) (M.op s y) (M.op s z) =
      M.op s (fun i => h (x i) (y i) (z i))) : Subsingleton A := by
  classical
  constructor
  intro a b
  by_contra ne
  let R : Set (Fin 4 → A) := {t | h (t 0) (t 1) (t 2) = t 3}
  have cl : PowerClosed M R := by
    intro s x hx
    change h _ _ _ = _; rw [comm]; exact congrArg (M.op s) (funext hx)
  let p : Op A 2 := fun x => if x 0 = b ∧ x 1 = b then b else a
  let rows : Fin 2 → Fin 4 → A := ![![a,a,b,b],![b,a,a,b]]
  have good (i : Fin 2) : rows i ∈ R := by fin_cases i; exact right a b; exact left b a
  have closed := polynomial_preserves_reflexive_power cl (fun x => left x x) (pc 2 p) rows good
  simp [R,p,rows,ne,left] at closed

/-- A homomorphic image of an idempotent sum inherits a compatible Mal'tsev
operation by the same term on the quotient. -/
theorem pc_image_of_sum_subsingleton [AddCommGroup G] {v : Op A (m+2)}
    (hi : Idempotent (sumOp (K := G) (m+2))) (f : G → A) (onto : Function.Surjective f)
    (hom : AlgHom (singleAlg (sumOp (m+2))) (singleAlg v) f)
    (pc : PolynomiallyComplete (singleAlg v)) : Subsingleton A := by
  let H (a b c : A) := v (Fin.cons a (Fin.cons c (fun _ => b)))
  have mapH (x y z : G) : H (f x) (f y) (f z) = f (x-y+z) := by
    have evaluate (g : Fin (m+2) → G) : f (sumOp (m+2) g) = v (f ∘ g) := hom () g
    rw [← sum_heap_minor m hi,evaluate]
    apply congrArg v; funext i
    refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  apply pc_maltsev_subsingleton pc H
  · intro a b; obtain ⟨x,rfl⟩ := onto a; obtain ⟨y,rfl⟩ := onto b; simp [mapH]
  · intro a b; obtain ⟨x,rfl⟩ := onto a; obtain ⟨y,rfl⟩ := onto b; simp [mapH]
  · intro s
    change ∀ x y z : Fin (m+2) → A, H (v x) (v y) (v z) = v (fun i => H (x i) (y i) (z i))
    intro x y z
    choose a ha using fun i => onto (x i)
    choose b hb using fun i => onto (y i)
    choose c hc using fun i => onto (z i)
    have evaluate (g : Fin (m+2) → G) : v (f ∘ g) = f (sumOp (m+2) g) := (hom () g).symm
    rw [← show f ∘ a = x from funext ha,← show f ∘ b = y from funext hb,
      ← show f ∘ c = z from funext hc,evaluate,evaluate,evaluate,mapH]
    simp only [Function.comp_apply,mapH]
    rw [← show f ∘ (fun i => a i-b i+c i) = (fun i => f (a i-b i+c i)) from rfl,evaluate]
    simp [sumOp,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem special_sum_of_idempotent [AddCommGroup G] (m : Nat)
    (hi : Idempotent (sumOp (K := G) (m+2))) : SpecialWNU (sumOp (K := G) (m+2)) := by
  have val (i : Fin (m+2)) (a b : G) : sumOp (m+2) (spike i a b) = b := by
    have e : spike i a b = fun j => a + if j = i then b-a else 0 := by
      funext j; by_cases h : j = i <;> simp [spike,h]
    rw [e]; simp only [sumOp,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    change sumOp (m+2) (fun _ => a) + (b-a) = b
    rw [hi]; abel
  exact ⟨⟨by omega,hi,fun a b i j => (val i a b).trans (val j a b).symm⟩,
    fun a b i => by simp only [val]⟩

/-- Every subdirect compatible relation between the prime sum algebra and
a binary-absorption-free PC factor is the full product (7.29, mixed pair). -/
theorem pc_prime_pair_full [Fintype B] [Nonempty B] (p m : Nat) [Fact p.Prime]
    (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {v : Op B (m+2)}
    (hv : SpecialWNU v) (bf : BinaryFree (singleAlg v)) (pc : PolynomiallyComplete (singleAlg v))
    {R : ZMod p → B → Prop} (cl : Compatible (singleAlg (sumOp (m+2))) (singleAlg v) R)
    (sd : Subdirect R) : ∀ a b, R a b := by
  classical
  have cf : CenterFree (sumOp (K := ZMod p) (m+2)) :=
    fun _ h ne => prime_sum_absorber_full p _ hi (central_absorbing h) ne
  rcases pc_subdirect_function_or_full (special_sum_of_idempotent m hi) hv cf bf pc cl sd with uq | full
  · let f (a : ZMod p) := (uq a).choose
    have edge (a) : R a (f a) := (uq a).choose_spec.1
    have eqn {a b} (h : R a b) : b = f a := (uq a).unique h (edge a)
    have onto : Function.Surjective f := by intro b; obtain ⟨a,h⟩ := sd.2 b; exact ⟨a,(eqn h).symm⟩
    have hom : AlgHom (singleAlg (sumOp (m+2))) (singleAlg v) f :=
      fun s x => (eqn (cl s x (f ∘ x) (fun i => edge _))).symm
    have _ := pc_image_of_sum_subsingleton hi f onto hom pc
    exact fun a b => (Subsingleton.elim (f a) b) ▸ edge a
  · exact full

end ZhukCSP
