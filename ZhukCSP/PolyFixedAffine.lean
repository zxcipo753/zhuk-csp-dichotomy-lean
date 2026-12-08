import ZhukCSP.PolyAffineTotalCost
import ZhukCSP.PolyMixedTables

namespace ZhukCSP.PolyAffine

open PolyMixed Gaussian

variable {k : Nat} {p dim : Fin k → Nat} [∀ i, Fact (p i).Prime] {S : Signature}

/-- Flatten all occurrences in an input relation within each characteristic.
No template relation needs to be supplied in equation form. -/
def flattened [Fintype A] [DecidableEq A] (e : A ≃ Space p dim) (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) (r : S.Sym) : Finset (Space p (fun i => S.ar r * dim i)) :=
  (@Finset.filter _ (T.rel r) (dec r) Finset.univ).image (fun t => localVector (e ∘ t))

def fromTables [Fintype A] [DecidableEq A] (e : A ≃ Space p dim) (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) : Language S p dim :=
  ⟨fun r => equations (flattened e T dec r)⟩

omit [∀ i, Fact (p i).Prime] in
theorem flatten_spec [Fintype A] [DecidableEq A] (e : A ≃ Space p dim) (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) (r) (t : Tuple A (S.ar r)) :
    localVector (e ∘ t) ∈ flattened e T dec r ↔ T.rel r t := by
  constructor
  · rintro h; obtain ⟨y,hy,h⟩ := Finset.mem_image.mp h
    have same : y = t := by
      funext j; apply e.injective; funext i l
      simpa [localVector] using congrFun (congrFun h i) (finProdFinEquiv (j,l))
    exact same ▸ (Finset.mem_filter.mp hy).2
  · intro h; exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem flattened_heap [Fintype A] [DecidableEq A] (e : A ≃ Space p dim) (T : Template S A)
    (dec : ∀ r, DecidablePred (T.rel r)) {w : Op A (m+2)} (poly : Poly T w)
    (hom : ∀ t, e (w t) = ∑ j, e (t j)) (idem : Idempotent w) (r) :
    HeapClosed (↑(flattened e T dec r) : Set (Space p (fun i => S.ar r * dim i))) := by
  rintro _ hx _ hy _ hz
  obtain ⟨x,rowx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,rowy,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨z,rowz,rfl⟩ := Finset.mem_image.mp hz
  let t : Fin (m+2) → Tuple A (S.ar r) := Fin.cons x (Fin.cons z (fun _ => y))
  have inT : ∀ j, T.rel r (t j) := Fin.forall_fin_succ.mpr ⟨(Finset.mem_filter.mp rowx).2,
    Fin.forall_fin_succ.mpr ⟨(Finset.mem_filter.mp rowz).2,fun _ => (Finset.mem_filter.mp rowy).2⟩⟩
  have idp : Idempotent (sumOp (K := Space p dim) (m+2)) := by
    intro a; obtain ⟨b,rfl⟩ := e.surjective a
    exact (hom (fun _ => b)).symm.trans (congrArg e (idem b))
  let s j := w (fun l => t l j)
  refine Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,poly r t inT⟩,?_⟩
  have point j : e (s j) = e (x j) - e (y j) + e (z j) := by
    rw [show e (s j) = ∑ l, e (t l j) from hom _]
    convert sum_heap_minor m idp (e (x j)) (e (y j)) (e (z j)) using 1
    simp [sumOp,t,Fin.sum_univ_succ]
  funext i b; exact congrFun (congrFun (point (finProdFinEquiv.symm b).1) i) (finProdFinEquiv.symm b).2

theorem fromTables_rel [Nonempty (Fin k)] [Fintype A] [DecidableEq A] (e : A ≃ Space p dim)
    (T : Template S A) (dec : ∀ r, DecidablePred (T.rel r)) (distinct : Function.Injective p)
    (heap : ∀ r, HeapClosed (↑(flattened e T dec r) : Set (Space p (fun i => S.ar r * dim i)))) (r) (t : Tuple A (S.ar r)) :
    (fromTables e T dec).template.rel r (e ∘ t) ↔ T.rel r t := by
  let U := flattened e T dec r
  let x := localVector (e ∘ t)
  rw [← flatten_spec e T dec r t]
  change (∀ i, Satisfies (equations U i) (x i)) ↔ x ∈ U
  rw [← equations_spec distinct U (heap r) x]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  let i := Classical.ofNonempty (α := Fin k)
  have hi := (tableEquations_spec (p i) _ (block_heap U (heap r) i) _).mp (h i)
  obtain ⟨a,ha,_⟩ := Finset.mem_image.mp hi; exact ⟨a,ha⟩

/-- One finite compilation works for every instance of the original
extensional template carried bijectively by a mixed-prime sum algebra. -/
theorem affine_template_bit_complexity [Nonempty (Fin k)] [Fintype A] [DecidableEq A]
    (e : A ≃ Space p dim) (T : Template S A) (dec : ∀ r, DecidablePred (T.rel r))
    (distinct : Function.Injective p) {w : Op A (m+2)} (poly : Poly T w)
    (hom : ∀ t, e (w t) = ∑ j, e (t j)) (idem : Idempotent w) :
    ∃ C : Nat, ∀ {n} (I : Instance S (Fin n)) (rows : List I.Row), (∀ j, j ∈ rows) →
      let result := measured (fromTables e T dec) (rows.map I.atom)
      (result.1 = true ↔ Solvable T I) ∧ result.2 ≤ C*(n+rows.length+1)^5 := by
  let L := fromTables e T dec
  have rel := fromTables_rel e T dec distinct (flattened_heap e T dec poly hom idem)
  refine ⟨(k+1)*(8192*(templateBound L+1)^6+2),fun I rows all => ?_⟩
  have cost := affine_bit_complexity L (rows.map I.atom)
  have eval {n} (a : Atom S (Fin n)) (s : Fin n → A) : a.eval L.template (e ∘ s) ↔ a.eval T s := by
    cases a with
    | eq u v => exact e.injective.eq_iff
    | rel r sc => exact rel r (s ∘ sc)
  have valid := (measured_correct L (rows.map I.atom)) ▸ decide_instance L I rows all
  refine ⟨valid.trans ⟨fun ⟨z,h⟩ => ⟨e.symm ∘ z,fun j => (eval _ _).mp ?_⟩,
    fun ⟨s,h⟩ => ⟨e ∘ s,fun j => (eval _ _).mpr (h j)⟩⟩,by simpa using cost.2⟩
  simpa only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] using h j

end ZhukCSP.PolyAffine
