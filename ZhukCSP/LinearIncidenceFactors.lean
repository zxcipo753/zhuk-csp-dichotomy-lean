import ZhukCSP.LinearFiberSizes
import ZhukCSP.PrimeCharacterSeparation

namespace ZhukCSP

namespace Congruence

theorem sum_heap [AddCommGroup G] {m : Nat} (θ : Congruence (singleAlg (sumOp (K := G) (m+2))))
    (hi : Idempotent (sumOp (K := G) (m+2))) {a b c d e f : G}
    (h1 : θ.r a d) (h2 : θ.r b e) (h3 : θ.r c f) : θ.r (a-b+c) (d-e+f) := by
  rw [← sum_heap_minor m hi,← sum_heap_minor m hi d e f]
  exact θ.compat () _ _ (Fin.forall_fin_succ.mpr ⟨h1,Fin.forall_fin_succ.mpr ⟨h3,fun _ => h2⟩⟩)

def direction [AddCommGroup G] (θ : Congruence (singleAlg (sumOp (K := G) (m+2))))
    (hi : Idempotent (sumOp (K := G) (m+2))) : AddSubgroup G where
  carrier := {x | θ.r x 0}
  zero_mem' := θ.refl 0
  add_mem' := fun hx hy => by simpa using θ.sum_heap hi hx (θ.refl 0) hy
  neg_mem' := fun hx => by simpa using θ.sum_heap hi (θ.refl 0) hx (θ.refl 0)

theorem sum_quotient_eq [AddCommGroup G] (θ : Congruence (singleAlg (sumOp (K := G) (m+2))))
    (hi : Idempotent (sumOp (K := G) (m+2))) (a b : G) :
    QuotientAddGroup.mk' (θ.direction hi) a = QuotientAddGroup.mk' (θ.direction hi) b ↔ θ.r a b := by
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff (N := θ.direction hi) _).trans
  change θ.r (a-b) 0 ↔ θ.r a b
  exact ⟨fun h => by simpa using θ.sum_heap hi h (θ.refl 0) (θ.refl b),
    fun h => by simpa using θ.sum_heap hi h (θ.refl b) (θ.refl 0)⟩

end Congruence

/-- A rectangular subdirect incidence gives an actual sum quotient on
the first carrier. With squarefree exponent its fibers are saturated under
every pair in the prime kernel of the first carrier (7.24.1). -/
theorem linear_incidence_saturation [Finite G] [AddCommGroup G] {w : Op A (m+2)}
    (hi : Idempotent (sumOp (K := G) (m+2))) {d : Nat} (sq : Squarefree d) (kill : ∀ z : G, d • z = 0)
    {R : A → G → Prop} (cl : Compatible (singleAlg w) (singleAlg (sumOp (m+2))) R)
    (sd : Subdirect R) (rect : RectangularAt R) {a b : A} (con : (primeKernel w).r a b) {z : G}
    (az : R a z) : R b z := by
  classical
  let θ := rectangularCongruence (R := fun z a => R a z) (fun s x y h => cl s y x h) sd.2
    (fun h1 h2 h3 => rect h3 h2 h1)
  let H := θ.direction hi
  let π := QuotientAddGroup.mk' H
  choose c edge using sd.1
  let g (a : A) := π (c a)
  have tag {a : A} {y : G} (h : R a y) : g a = π y :=
    (θ.sum_quotient_eq hi ..).mpr ⟨a,edge a,h⟩
  have sur : Function.Surjective π := QuotientAddGroup.mk_surjective
  have onto : Function.Surjective g := by
    intro q; obtain ⟨y,rfl⟩ := sur q
    obtain ⟨a,h⟩ := sd.2 y; exact ⟨a,tag h⟩
  have hom : AlgHom (singleAlg w) (singleAlg (sumOp (m+2))) g := by
    intro s x
    exact (tag (cl s x (c ∘ x) (fun i => edge _))).trans (map_sum π (c ∘ x) Finset.univ)
  have killed (q : G ⧸ H) : d • q = 0 := by
    obtain ⟨y,rfl⟩ := sur q
    exact (map_nsmul π d y).symm.trans ((congrArg π (kill y)).trans (map_zero π))
  have same : g a = g b := by
    by_contra ne
    obtain ⟨p,hp,f,ontoF,diff⟩ := separating_prime_character sq killed ne
    let : Fact p.Prime := ⟨hp⟩
    exact diff (con p (f ∘ g) (ontoF.comp onto) (fun s x => (congrArg f (hom s x)).trans (map_sum f (g ∘ x) Finset.univ)))
  obtain ⟨x,hb,hz⟩ := (θ.sum_quotient_eq hi (c b) z).mp (same.symm.trans (tag az))
  exact rect (edge b) hb hz

end ZhukCSP
