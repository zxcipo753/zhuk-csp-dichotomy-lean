import ZhukCSP.FullStarFactors

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- If one chart carries a compatible difference relation on the entire
carrier, the original special operation is the group sum in that chart. -/
theorem sum_of_invariant_difference {G : Type} [AddCommGroup G] (e : X ≃ G)
    (stable : ∀ a b c d : Fin (m+2) → X, (∀ i, e (a i) - e (b i) = e (c i) - e (d i)) →
      e (X.op a) - e (X.op b) = e (X.op c) - e (X.op d)) (x : Fin (m+2) → X) :
    e (X.op x) = ∑ i, e (x i) := by
  let u : Op G (m+2) := fun y => e (X.op (e.symm ∘ y))
  have hom : AlgHom (algebra X) (singleAlg u) e := fun _ y =>
    congrArg (fun z => e (X.op z)) (funext (fun i => (e.symm_apply_apply (y i)).symm))
  have hw := special_wnu_image X.special hom e.surjective
  have pres : Preserves u parallelogram := by
    intro z hz
    let col (j : Fin 4) (i : Fin (m+2)) := e.symm (z i j)
    have good (i) : e (col 0 i) - e (col 1 i) = e (col 3 i) - e (col 2 i) := by
      simpa only [col,Equiv.apply_symm_apply] using
        (eq_sub_iff_add_eq.mpr (hz i : z i 0 - z i 1 + z i 2 = z i 3))
    exact eq_sub_iff_add_eq.mp (stable (col 0) (col 1) (col 3) (col 2) good)
  exact (hom () x).trans (special_affine_is_sum hw pres (e ∘ x))

/-- Lemma 11 for equality on a quotient. Full star makes the one block
a vector space. Its coordinate kernels are congruences, and simplicity
forces every separating coordinate to identify the whole carrier with
one prime field. There is no freeness assumption. -/
theorem full_star_linear_prime (lin : LinearEquality X)
    (total : ∀ a b, congruenceStar (equalityCongruence (algebra X)) a b) :
    ∃ p, p.Prime ∧ ∃ e : X ≃ ZMod p, ∀ x, e (X.op x) = ∑ i, e (x i) := by
  classical
  obtain ⟨⟨a,b,_,apart⟩,δ,star,p,hp,R,compat,_,charts⟩ := lin
  obtain ⟨n,chart,law⟩ := charts a
  let put : X ≃ {x // δ.r a x} := ⟨fun x => ⟨x,(star a x).mpr (total a x)⟩,
    Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let e := put.trans chart
  have rows (a b c d : X) : R a b c d ↔ e a - e b = e c - e d := law (put a) (put b) (put c) (put d)
  have sum := sum_of_invariant_difference e (fun a b c d h => (rows ..).mp
    (compat a b c d (fun i => (rows ..).mpr (h i))))
  have sep : ∃ j, e a j ≠ e b j := by
    by_contra! same
    exact apart (e.injective (funext same))
  obtain ⟨j,ne⟩ := sep
  let f (x : X) := e x j
  have onto : Function.Surjective f := fun t => ⟨e.symm (fun _ => t),congrFun (e.apply_symm_apply _) j⟩
  let ev : (Fin n → ZMod p) →+ ZMod p :=
    { toFun := fun z => z j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hom : AlgHom (algebra X) (singleAlg (sumOp (K := ZMod p) (m+2))) f := by
    rintro ⟨⟩ x
    exact (congrArg ev (sum x)).trans (map_sum ev (e ∘ x) Finset.univ)
  have inj : Function.Injective f := by
    rcases simple_of_full_star total (kernelCongruence hom) with id | all
    · exact fun {_ _} h => id _ _ h
    · exact (ne (all a b)).elim
  exact ⟨p,hp,Equiv.ofBijective f ⟨inj,onto⟩,fun x => hom () x⟩

end ZhukCSP.Simplified
