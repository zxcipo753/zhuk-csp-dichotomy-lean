import ZhukCSP.Absorption
import ZhukCSP.Examples
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod

namespace ZhukCSP

def HeapClosed [AddCommGroup A] (U : Set A) := ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x - y + z ∈ U

def heapDirection [AddCommGroup A] {U : Set A} (h : HeapClosed U) {a : A} (ha : a ∈ U) :
    AddSubgroup A where
  carrier := {x | x + a ∈ U}
  zero_mem' := by simpa using ha
  add_mem' := by
    intro x y hx hy
    have hz := h (x+a) hx a ha (y+a) hy
    change x+y+a ∈ U
    rwa [show x+a-a+(y+a) = x+y+a by abel] at hz
  neg_mem' := by
    intro x hx
    have hz := h a ha (x+a) hx a ha
    change -x+a ∈ U
    rwa [show a-(x+a)+a = -x+a by abel] at hz

theorem heap_coset_iff [AddCommGroup A] {U : Set A} (h : HeapClosed U) {a : A} (ha : a ∈ U)
    (x : A) : x ∈ U ↔ x - a ∈ heapDirection h ha := by
  change x ∈ U ↔ x - a + a ∈ U
  rw [sub_add_cancel]

theorem prime_module_coset [AddCommGroup A] (p : Nat) [Fact p.Prime] [Module (ZMod p) A]
    {U : Set A} (h : HeapClosed U) {a : A} (ha : a ∈ U) :
    ∃ L : Submodule (ZMod p) A, ∀ x, x ∈ U ↔ x-a ∈ L :=
  ⟨(heapDirection h ha).toZModSubmodule p, heap_coset_iff h ha⟩

/-- The affine parallelogram relation, with a fixed ordering of its four corners. -/
def parallelogram [AddCommGroup A] : Rel A 4 := fun x => x 0 - x 1 + x 2 = x 3

theorem heap_hom_of_preserves [AddCommGroup A] {w : Op A m} (h : Preserves w parallelogram)
    (x y z : Tuple A m) : w (x-y+z) = w x - w y + w z :=
  (h (fun i => ![x i,y i,z i,x i - y i + z i]) (fun _ => rfl)).symm

/-- A WNU preserving affine parallelograms is a sum of copies of one additive map. -/
theorem affine_wnu_coefficients [AddCommGroup A] {w : Op A m} (hw : IsWNU w)
    (hp : Preserves w parallelogram) :
    ∃ L : A →+ A, (∀ x, w x = ∑ i, L (x i)) ∧ ∀ i a, L a = w (spike i 0 a) := by
  classical
  let F : (Tuple A m) →+ A := {
    toFun := w
    map_zero' := hw.2.1 0
    map_add' := fun x y => by
      have h := heap_hom_of_preserves hp x 0 y
      simpa only [sub_zero,show w 0 = 0 from hw.2.1 0] using h }
  let i₀ : Fin m := ⟨0,by have := hw.1; omega⟩
  let L := F.comp (AddMonoidHom.single (fun _ : Fin m => A) i₀)
  have eqn (i : Fin m) (a : A) : L a = w (spike i 0 a) := by
    apply Eq.trans _ (hw.2.2 0 a i₀ i)
    change w (Pi.single i₀ a) = w (spike i₀ 0 a)
    apply congrArg w; funext j; by_cases e : j = i₀ <;> simp [spike,e]
  refine ⟨L,fun x => ?_,eqn⟩
  have decomp : (∑ i, spike i 0 (x i)) = x := by
    funext j
    simp [Finset.sum_apply,spike]
  change F x = _
  conv_lhs => rw [← decomp,map_sum]
  exact Finset.sum_congr rfl (fun i _ => (eqn i (x i)).symm)

/-- The special identity forces the common affine coefficient to be the identity. -/
theorem special_affine_is_sum [AddCommGroup A] {w : Op A m} (hw : SpecialWNU w)
    (hp : Preserves w parallelogram) (x : Tuple A m) : w x = ∑ i, x i := by
  obtain ⟨L,repr,sp⟩ := affine_wnu_coefficients hw.1 hp
  let i : Fin m := ⟨0,by have := hw.1.1; omega⟩
  have idem (a : A) : L (L a) = L a := by
    rw [sp i a,sp i (w (spike i 0 a)),hw.2 0 a i]
  have fixed (a : A) : L a = a := by
    have he : (∑ _ : Fin m, L a) = a := (repr (fun _ => a)).symm.trans (hw.1.2.1 a)
    calc
      L a = L (∑ _ : Fin m, L a) := congrArg L he.symm
      _ = ∑ _ : Fin m, L a := by rw [map_sum]; simp only [idem]
      _ = a := he
  simp only [repr, fixed]

theorem heap_congruence_subgroup [AddCommGroup A] (θ : Congruence (singleAlg (affine (A := A)))) :
    ∃ H : AddSubgroup A, ∀ x y, θ.r x y ↔ x-y ∈ H := by
  have heap (x y z x' y' z' : A) (hx : θ.r x x') (hy : θ.r y y') (hz : θ.r z z') :
      θ.r (x-y+z) (x'-y'+z') :=
    θ.compat () ![x,y,z] ![x',y',z'] (by intro i; fin_cases i <;> assumption)
  let H : AddSubgroup A := {
    carrier := {x | θ.r x 0}
    zero_mem' := θ.refl 0
    add_mem' := fun {x y} hx hy => by simpa using heap x 0 y 0 0 0 hx (θ.refl _) hy
    neg_mem' := fun {x} hx => by simpa using heap 0 x 0 0 0 0 (θ.refl _) hx (θ.refl _) }
  refine ⟨H,fun x y => ⟨fun h => ?_,fun h => ?_⟩⟩
  · change θ.r (x-y) 0
    simpa using heap x y 0 y y 0 h (θ.refl _) (θ.refl _)
  · simpa using heap (x-y) 0 y 0 0 y h (θ.refl _) (θ.refl _)

theorem majority_fails_affine_parity : IsWNU majority ∧ ¬ Preserves majority parity := by
  refine ⟨majority_wnu,fun h => ?_⟩
  let x : Fin 3 → Tuple Bool 3 := ![![false,false,false],![true,false,true],![false,true,true]]
  have bad := h x (by intro i; fin_cases i <;> rfl)
  contradiction

def weightedOp [CommRing K] (coeff : Tuple K m) : Op K m := fun x => ∑ i, coeff i * x i

theorem weighted_preserves_equation (p : Nat) (coeff : Tuple (ZMod p) m) (unit : ∑ i, coeff i = 1)
    (c : Tuple (ZMod p) n) (d : ZMod p) : Preserves (weightedOp coeff) (linearEquation p c d) := by
  intro x hx
  change ∑ j, c j * (∑ i, coeff i * x i j) = d
  calc
    _ = ∑ i, coeff i * (∑ j, c j * x i j) := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; funext i
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = (∑ i, coeff i) * d := by simp only [show ∀ i, ∑ j, c j * x i j = d from hx,Finset.sum_mul]
    _ = d := by rw [unit,one_mul]

theorem affine_wnu_preserves_equations (p : Nat) [Fact p.Prime] {w : Op (ZMod p) m}
    (hw : IsWNU w) (hp : Preserves w parallelogram) (c : Tuple (ZMod p) n) (d : ZMod p) :
    Preserves w (linearEquation p c d) := by
  obtain ⟨L,repr,_⟩ := affine_wnu_coefficients hw hp
  have scalar (z : ZMod p) : L z = L 1 * z := by
    have he : z.val • (1 : ZMod p) = z := by simp [nsmul_eq_mul]
    calc
      _ = L (z.val • 1) := congrArg L he.symm
      _ = L 1 * z := by rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]
  have eqn : w = weightedOp (fun _ : Fin m => L 1) := by
    funext x; exact (repr x).trans (Finset.sum_congr rfl (fun i _ => scalar _))
  rw [eqn]; apply weighted_preserves_equation
  simpa [eqn,weightedOp] using hw.2.1 1

def sumOp [AddCommMonoid K] (m : Nat) : Op K m := fun x => ∑ i, x i

/-- Every term of the sum reduct is linear. Its coefficients are determined
without adjoining any parameters. -/
theorem sum_term_coefficients [CommRing K] (t : Term (oneOpSig m) (Fin n)) :
    ∃ coeff : Tuple K n, ∀ x, t.eval (singleAlg (sumOp (K := K) m)) x = weightedOp coeff x := by
  classical
  induction t with
  | var j =>
    refine ⟨fun i => if j=i then 1 else 0,fun x => ?_⟩
    simp [Term.eval,weightedOp,ite_mul]
  | app s ts ih =>
    choose f hf using ih
    refine ⟨fun i => ∑ j, f j i,fun x => ?_⟩
    change (∑ j, (ts j).eval _ x) = _
    simp only [hf,weightedOp,Finset.sum_mul]
    exact Finset.sum_comm

/-- The prime-field sum algebra has no proper nonempty absorber, even with an
absorption term of unbounded arity (Zhuk 7.21, prime factor). -/
theorem prime_sum_absorber_full (p m : Nat) [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) m))
    {C : Set (ZMod p)} (h : Absorbing (singleAlg (sumOp m)) C Set.univ) (ne : C.Nonempty) :
    C = Set.univ := by
  classical
  obtain ⟨k,_,_,_,_,t,ht⟩ := h
  obtain ⟨coeff,repr⟩ := sum_term_coefficients (K := ZMod p) t
  have total : ∑ i, coeff i = 1 := by
    simpa [weightedOp] using (repr (fun _ => 1)).symm.trans (term_idem (M := singleAlg (sumOp m)) (fun _ => hi) t 1)
  obtain ⟨j,hj⟩ : ∃ j, coeff j ≠ 0 := by by_contra! hall; simp [hall] at total
  obtain ⟨a,ha⟩ := ne
  apply Set.eq_univ_iff_forall.mpr
  intro b
  let x (i : Fin k) := a + (if j = i then (b-a)/coeff j else 0)
  have hx := ht x j (fun _ => Set.mem_univ _) (fun i hn => by simpa [x,Ne.symm hn] using ha)
  rw [repr] at hx
  have val : weightedOp coeff x = b := by
    simp [weightedOp,x,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,total,mul_ite]
    field_simp
    ring
  exact val ▸ hx

/-- A single repeated input supplies the negative coefficient of the affine heap
term for an idempotent sum of arity at least two. -/
theorem sum_heap_minor [AddCommGroup K] (m : Nat) (hi : Idempotent (sumOp (K := K) (m+2)))
    (x y z : K) : sumOp (m+2) (Fin.cons x (Fin.cons z (fun _ => y))) = x-y+z := by
  have e := hi y
  simp only [sumOp,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at e ⊢
  calc
    _ = x-y+z+(y+(y+∑ _ : Fin m, y)-y) := by abel
    _ = _ := by rw [e]; abel

theorem sum_invariant_iff_heap [AddCommGroup K] (m : Nat) (hi : Idempotent (sumOp (K := K) (m+2)))
    (R : Rel K n) : Preserves (sumOp (m+2)) R ↔ HeapClosed {x | R x} := by
  constructor
  · intro hr x hx y hy z hz
    let rows : Fin (m+2) → Tuple K n := Fin.cons x (Fin.cons z (fun _ => y))
    have hm := hr rows (Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩)
    have eqn : (fun i => sumOp (m+2) (fun j => rows j i)) = x-y+z := by
      funext i
      have er : (fun j => rows j i) = Fin.cons (x i) (Fin.cons (z i) (fun _ => y i)) := by
        funext j; refine Fin.cases rfl (fun j => ?_) j; exact Fin.cases rfl (fun _ => rfl) j
      rw [er]; exact sum_heap_minor m hi _ _ _
    exact eqn ▸ hm
  · intro hc x hx
    let a := x 0
    have ha : a ∈ {v | R v} := hx 0
    let H := heapDirection hc ha
    have hsum : (∑ i, (x i - a)) ∈ H := H.sum_mem (fun i _ => (heap_coset_iff hc ha (x i)).mp (hx i))
    have fixed : (∑ _ : Fin (m+2), a) = a := by funext j; simpa only [Finset.sum_apply,sumOp] using hi (a j)
    rw [Finset.sum_sub_distrib,fixed] at hsum
    have hp := (heap_coset_iff hc ha _).mpr hsum
    have eqn : (∑ i, x i) = (fun j => sumOp (m+2) (fun i => x i j)) := by
      funext j; rw [Finset.sum_apply]; rfl
    exact eqn ▸ (show R (∑ i, x i) from hp)

end ZhukCSP
