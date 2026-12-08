import ZhukCSP.PolyLearnEquation

namespace ZhukCSP.PolyMixed

variable {k : Nat} {p dim : Fin k → Nat} [hp : ∀ i, Fact (p i).Prime]

def unitAt (i : Fin k) (j : Fin (dim i)) : Space p dim :=
  Pi.single i (Pi.single j 1)

def probes (p dim : Fin k → Nat) [∀ i, Fact (p i).Prime] : List (Space p dim) :=
  0 :: (List.finRange k).flatMap (fun i => (List.finRange (dim i)).map (unitAt i))

def firstMiss (test : Space p dim → Bool) := (probes p dim).find? (fun x => !test x)

theorem add_span (H : AddSubgroup (Space p dim)) (basis : ∀ i j, unitAt i j ∈ H) (x : Space p dim) :
    x ∈ H := by
  rw [← Finset.univ_sum_single x]
  apply H.sum_mem; intro i _
  have split : Pi.single (M := fun j => Tuple (ZMod (p j)) (dim j)) i (x i) =
      ∑ j, (x i j).val • unitAt i j := by
    let f := AddMonoidHom.single (fun i => Tuple (ZMod (p i)) (dim i)) i
    change f (x i) = _
    conv_lhs => rw [← Finset.univ_sum_single (x i),map_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← show f (Pi.single j 1) = unitAt i j from rfl,← map_nsmul,← Pi.single_smul]
    simp [nsmul_eq_mul]
  rw [split]; exact H.sum_mem (fun j _ => H.nsmul_mem (basis i j) _)

theorem no_miss_iff (test : Space p dim → Bool) (heap : HeapClosed {x | test x = true}) :
    firstMiss test = none ↔ ∀ x, test x = true := by
  rw [firstMiss,List.find?_eq_none]
  constructor
  · intro h
    have yes z (hz : z ∈ probes p dim) : test z = true := by simpa using h z hz
    have zero : test 0 = true := yes 0 (by simp [probes])
    let H := heapDirection heap zero
    have basis (i : Fin k) (j : Fin (dim i)) : unitAt i j ∈ H := by
      have mem : unitAt (p := p) i j ∈ probes p dim := by
        simp only [probes,List.mem_cons,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
        exact Or.inr ⟨i,j,rfl⟩
      change test (unitAt i j + 0) = true
      simpa using yes _ mem
    intro x
    have hx := add_span H basis x
    change test (x+0) = true at hx; simpa using hx
  · intro full x _; simp [full]

theorem probe_count (p dim : Fin k → Nat) [∀ i, Fact (p i).Prime] : (probes p dim).length = 1 + ∑ i, dim i := by
  simp [probes,List.length_flatMap,List.sum_ofFn,← List.ofFn_eq_map,Nat.add_comm]

end ZhukCSP.PolyMixed
