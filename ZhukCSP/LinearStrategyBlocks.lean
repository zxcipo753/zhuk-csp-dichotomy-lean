import ZhukCSP.AffineStrategyFibers

namespace ZhukCSP

/-- A linear subuniverse is a closed union of classes of the intersection
of the kernels of all linear prime quotients (§6.5). -/
def LinearStrategyBlock (w : Op A k) (U : Set A) :=
  IsSubuniverse (singleAlg w) U ∧ ∀ a b, (primeKernel w).r a b → a ∈ U → b ∈ U

structure PrimeSumCoordinate (w : Op A k) where
  prime : Nat
  primality : prime.Prime
  label : A → ZMod prime
  onto : Function.Surjective label
  hom : AlgHom (singleAlg w) (singleAlg (sumOp k)) label

def primeCoordinates (w : Op A k) (a : A) (i : PrimeSumCoordinate w) := i.label a

theorem primeCoordinates_kernel (w : Op A k) (a b : A) :
    (primeKernel w).r a b ↔ primeCoordinates w a = primeCoordinates w b := by
  constructor
  · intro h; funext i
    let : Fact i.prime.Prime := ⟨i.primality⟩
    exact h i.prime i.label i.onto i.hom
  · intro h p fact f onto hom
    exact congrFun h (PrimeSumCoordinate.mk p fact.out f onto hom)

theorem primeCoordinates_hom (w : Op A k) : AlgHom (singleAlg w) (singleAlg (sumOp k))
    (primeCoordinates w) := by
  intro s x; funext i
  simpa [primeCoordinates,singleAlg,sumOp,Finset.sum_apply,Function.comp_def] using i.hom s x

theorem primeCoordinates_idem {w : Op A k} (hw : Idempotent w) :
    Idempotent (sumOp (K := (i : PrimeSumCoordinate w) → ZMod i.prime) k) := by
  intro a; funext i
  obtain ⟨x,hx⟩ := i.onto (a i)
  have e := (i.hom () (fun _ => x)).symm.trans (congrArg i.label (hw x))
  simpa [singleAlg,sumOp,Function.comp_def,Finset.sum_apply,hx] using e

/-- Quotient the simultaneous prime coordinates by the direction subgroup
of the block. Equality of the resulting label detects membership exactly. -/
theorem LinearStrategyBlock.sumFiber {w : Op A (m+2)} (hw : Idempotent w) {U : Set A}
    (h : LinearStrategyBlock w U) (ne : U.Nonempty) : SumFiber w U := by
  classical
  let q := primeCoordinates w
  have hi := primeCoordinates_idem hw
  have hq := primeCoordinates_hom w
  have heap : HeapClosed (q '' U) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact ⟨heapMinor w x y z,h.1 () _
      (Fin.forall_fin_succ.mpr ⟨hx,Fin.forall_fin_succ.mpr ⟨hz,fun _ => hy⟩⟩),sum_label_heap hi hq ..⟩
  obtain ⟨a,ha⟩ := ne
  have anchor : q a ∈ q '' U := ⟨a,ha,rfl⟩
  let H := heapDirection heap anchor
  let π := QuotientAddGroup.mk' H
  have hom : AlgHom (singleAlg (sumOp (m+2))) (singleAlg (sumOp (m+2))) π :=
    fun _ x => map_sum π x Finset.univ
  have onto : Function.Surjective π := QuotientAddGroup.mk_surjective
  have e (x) : π (q x) = π (q a) ↔ q x ∈ q '' U := by
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff (N := H) _).trans (heap_coset_iff heap anchor _).symm
  refine ⟨_,inferInstance,?_,π ∘ q,π (q a),fun s x => (congrArg π (hq s x)).trans (hom s _),?_⟩
  · intro z; obtain ⟨b,rfl⟩ := onto z
    exact (hom () (fun _ => b)).symm.trans (congrArg π (hi b))
  · intro x
    exact ⟨fun hx => (e x).mpr ⟨x,hx,rfl⟩, fun he => by
      obtain ⟨y,hy,eqn⟩ := (e x).mp he
      exact h.2 y x ((primeCoordinates_kernel ..).mpr eqn) hy⟩

end ZhukCSP
