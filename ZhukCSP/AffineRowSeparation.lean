import ZhukCSP.PrimeCharacterSeparation
import ZhukCSP.ConstraintCovers
import ZhukCSP.LinearLifting

namespace ZhukCSP.Simplified

/-- Separate any external point from a nonempty affine coset over a finite
abelian group of squarefree exponent by a single prime-field equation. -/
theorem affine_coset_separator [AddCommGroup Q] [Finite Q] {d : Nat} (sq : Squarefree d)
    (kill : ∀ q : Q, d • q = 0) {U : Set Q} (heap : HeapClosed U) {a b : Q}
    (ha : a ∈ U) (hb : b ∉ U) :
    ∃ p, p.Prime ∧ ∃ f : Q →+ ZMod p, Function.Surjective f ∧
      (∀ x ∈ U, f x = f a) ∧ f b ≠ f a := by
  let H := heapDirection heap ha
  let π := QuotientAddGroup.mk' H
  have onto : Function.Surjective π := QuotientAddGroup.mk_surjective
  have eqn (x) : π x = π a ↔ x ∈ U := by
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff (N := H) _).trans (heap_coset_iff heap ha x).symm
  have killed (x : Q ⧸ H) : d • x = 0 := by
    obtain ⟨z,rfl⟩ := onto x
    exact (map_nsmul π d z).symm.trans ((congrArg π (kill z)).trans (map_zero π))
  obtain ⟨p,hp,f,of',sep⟩ := separating_prime_character sq killed (fun e => hb ((eqn b).mp e))
  exact ⟨p,hp,f.comp π,of'.comp onto,fun x hx => congrArg f ((eqn x).mpr hx),sep⟩

/-- The labels attained by a compatible row are closed under the ternary
heap, even if the original row has no affine structure. -/
theorem row_image_heap [AddCommGroup Q] {v : Op A (m+2)} {R : Set A}
    (cl : IsSubuniverse (singleAlg v) R) {read : A → Q}
    (hom : AlgHom (singleAlg v) (singleAlg (sumOp (m+2))) read)
    (hi : Idempotent (sumOp (K := Q) (m+2))) : HeapClosed (read '' R) := by
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _ ⟨c,hc,rfl⟩
  let t : Fin (m+2) → A := Fin.cons a (Fin.cons c (fun _ => b))
  have he : read ∘ t = Fin.cons (read a) (Fin.cons (read c) (fun _ : Fin m => read b)) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  exact ⟨v t,cl () t (Fin.forall_fin_succ.mpr ⟨ha,Fin.forall_fin_succ.mpr ⟨hc,fun _ => hb⟩⟩),
    (hom () t).trans ((congrArg (sumOp (m+2)) he).trans (sum_heap_minor m hi ..))⟩

/-- A crucial row missing an entire linear fibre is the inverse image of
one prime-field equation. No connectedness or prior incidence label is needed. -/
theorem critical_row_equation [AddCommGroup Q] [Finite Q] {d : Nat} (sq : Squarefree d)
    (kill : ∀ q : Q, d • q = 0) {v : Op A (m+2)} {R : Set A}
    (cl : IsSubuniverse (singleAlg v) R) {read : A → Q}
    (hom : AlgHom (singleAlg v) (singleAlg (sumOp (m+2))) read)
    (hi : Idempotent (sumOp (K := Q) (m+2))) (live : R.Nonempty) {z : A}
    (all : z ∈ relationCover (singleAlg v) R) (missing : read z ∉ read '' R) :
    ∃ p, p.Prime ∧ ∃ (f : Q →+ ZMod p) (c : ZMod p), Function.Surjective f ∧
      R = {x | f (read x) = c} ∧ f (read z) ≠ c := by
  classical
  obtain ⟨b,hb⟩ := live
  obtain ⟨p,hp,f,onto,eqn,apart⟩ := affine_coset_separator sq kill (row_image_heap cl hom hi)
    (Set.mem_image_of_mem read hb) missing
  let P := {x | f (read x) = f (read b)}
  have sub : R ⊆ P := fun x hx => eqn _ (Set.mem_image_of_mem read hx)
  have closed : IsSubuniverse (singleAlg v) P := by
    intro s x hx
    change f (read (v x)) = f (read b)
    have map (y : Fin (m+2) → Q) : f (sumOp (m+2) y) = ∑ j, f (y j) := map_sum f _ _
    calc
      _ = ∑ j, f (read (x j)) := (congrArg f (hom s x)).trans (map _)
      _ = ∑ _ : Fin (m+2), f (read b) := Finset.sum_congr rfl (fun j _ => hx j)
      _ = f (read b) := (map (fun _ => read b)).symm.trans (congrArg f (hi _))
  exact ⟨p,hp,f,_,onto,Classical.byContradiction (fun ne => apart (all P closed (lt_of_le_of_ne sub ne))),apart⟩

end ZhukCSP.Simplified
