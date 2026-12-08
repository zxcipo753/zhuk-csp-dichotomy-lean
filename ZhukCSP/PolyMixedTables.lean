import ZhukCSP.PolyParameterBasis

namespace ZhukCSP.PolyMixed

open Gaussian

variable {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime]

/-- Multiplying by the product of the other primes kills all the other
blocks. Normalize this multiplier to one in the retained field. -/
theorem isolate (distinct : Function.Injective p) (H : AddSubgroup (Space p dim)) (i)
    {x : Space p dim} (hx : x ∈ H) : Pi.single i (x i) ∈ H := by
  classical
  let others := Finset.univ.erase i
  let M := ∏ j ∈ others, p j
  have unitM : (M : ZMod (p i)) ≠ 0 := by
    change ((∏ j ∈ others, p j : Nat) : ZMod (p i)) ≠ 0
    rw [Nat.cast_prod,Finset.prod_ne_zero_iff]
    intro j hj h
    have div := (ZMod.natCast_eq_zero_iff _ _).mp h
    exact (Finset.mem_erase.mp hj).1 (distinct ((Nat.prime_dvd_prime_iff_eq (hp i).out (hp j).out).mp div).symm)
  let N := M * ((M : ZMod (p i))⁻¹).val
  have good : (N : ZMod (p i)) = 1 := by simp [N,unitM]
  have zero j (ne : j ≠ i) : (N : ZMod (p j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    ((Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩ : j ∈ others)).trans
      (dvd_mul_right M _))
  have eqn : N • x = Pi.single i (x i) := by
    funext j b
    by_cases e : j = i
    · subst j; simp [Pi.smul_apply,nsmul_eq_mul,good]
    · rw [Pi.single_eq_of_ne e]; simp [Pi.smul_apply,nsmul_eq_mul,zero _ e]
  exact eqn ▸ H.nsmul_mem hx N

def blockRows (U : Finset (Space p dim)) (i : Fin k) := U.image (fun x => x i)

theorem product_of_heap (distinct : Function.Injective p) (U : Finset (Space p dim))
    (heap : HeapClosed (↑U : Set (Space p dim))) (x : Space p dim) :
    x ∈ U ↔ U.Nonempty ∧ ∀ i, x i ∈ blockRows U i := by
  constructor
  · intro hx; exact ⟨⟨x,hx⟩,fun _ => Finset.mem_image_of_mem _ hx⟩
  · rintro ⟨⟨a,ha⟩,hit⟩
    let H := heapDirection heap ha
    apply (heap_coset_iff heap ha x).mpr
    rw [← Finset.univ_sum_single (x-a)]
    apply H.sum_mem; intro i _
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (hit i)
    have h := isolate distinct H i ((heap_coset_iff heap ha z).mp hz)
    change z i = x i at e
    simpa only [Pi.sub_apply,e] using h

theorem block_heap (U : Finset (Space p dim)) (heap : HeapClosed (↑U : Set (Space p dim))) (i) :
    HeapClosed (↑(blockRows U i) : Set (Tuple (ZMod (p i)) (dim i))) := by
  intro a ha b hb c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨x-y+z,heap _ hx _ hy _ hz,rfl⟩

/-- Compile a mixed table into separate dense systems. A feasibility flag
covers the empty table even on the product of zero blocks. -/
def equations (U : Finset (Space p dim)) (i : Fin k) := tableEquations (p i) (blockRows U i)

theorem equations_spec (distinct : Function.Injective p) (U : Finset (Space p dim))
    (heap : HeapClosed (↑U : Set (Space p dim))) (x : Space p dim) :
    (U.Nonempty ∧ ∀ i, Satisfies (equations U i) (x i)) ↔ x ∈ U := by
  rw [product_of_heap distinct U heap x]
  exact and_congr_right' (forall_congr' fun i => tableEquations_spec (p i) _ (block_heap U heap i) _)

end ZhukCSP.PolyMixed
