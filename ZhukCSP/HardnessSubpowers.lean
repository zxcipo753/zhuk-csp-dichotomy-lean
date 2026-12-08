import ZhukCSP.HardnessSimple

namespace ZhukCSP

def subsetAlg {M : Alg S A} {D : Set A} (hc : IsSubuniverse M D) : Alg S D :=
  ⟨fun s x => ⟨_,hc s _ (fun i => (x i).property)⟩⟩

theorem subset_hom {M : Alg S A} {D : Set A} (hc : IsSubuniverse M D) :
    AlgHom (subsetAlg hc) M Subtype.val := fun _ _ => rfl

theorem subset_idem {M : Alg S A} (hi : M.Idem) {D : Set A} (hc : IsSubuniverse M D) :
    (subsetAlg hc).Idem := fun s a => Subtype.ext (hi s a.val)

theorem subset_taylor {M : Alg S A} {D : Set A} (hc : IsSubuniverse M D)
    (t : Term S (Fin m)) (tay : IsTaylor (fun x => t.eval M x)) :
    IsTaylor (fun x => t.eval (subsetAlg hc) x) := by
  refine ⟨tay.1,fun a => Subtype.ext ((hom_term (subset_hom hc) t _).trans (tay.2.1 a.val)),?_⟩
  intro i
  obtain ⟨l,r,hl,hr,g⟩ := tay.2.2 i
  exact ⟨l,r,hl,hr,fun x => Subtype.ext ((hom_term (subset_hom hc) t _).trans
    ((g (Subtype.val ∘ x)).trans (hom_term (subset_hom hc) t _).symm))⟩

theorem quotient_idem {M : Alg S A} (hi : M.Idem) (θ : Congruence M) : θ.quotAlg.Idem := by
  intro s a
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
  exact ((quotient_hom θ) s (fun _ => a)).symm.trans (congrArg _ (hi s a))

theorem quotient_taylor {M : Alg S A} (θ : Congruence M) (hi : M.Idem)
    (t : Term S (Fin m)) (tay : IsTaylor (fun x => t.eval M x)) :
    IsTaylor (fun x => t.eval θ.quotAlg x) := by
  refine ⟨tay.1,term_idem (quotient_idem hi θ) t,?_⟩
  intro i
  obtain ⟨l,r,hl,hr,g⟩ := tay.2.2 i
  refine ⟨l,r,hl,hr,fun x => ?_⟩
  choose y hy using fun i => Quotient.mk_surjective (x i)
  let q := Quotient.mk θ.toSetoid
  have e : q ∘ y = x := funext hy
  rw [← e]
  exact (hom_term (quotient_hom θ) t (y ∘ l)).symm.trans
    ((congrArg q (g y)).trans (hom_term (quotient_hom θ) t (y ∘ r)))

namespace SymmetricPower

theorem restrictTo {M : Alg S A} {R : Set (I → A)} (H : SymmetricPower M I R)
    {D : Set A} (hc : IsSubuniverse M D) (hit : ∃ x ∈ R, ∀ j, x j ∈ D) :
    SymmetricPower (subsetAlg hc) I {v | Subtype.val ∘ v ∈ R} := by
  obtain ⟨x,hx,g⟩ := hit
  exact ⟨⟨fun j => ⟨x j,g j⟩,hx⟩,fun s v hv => H.closed s _ hv,
    fun _ hv e => H.perm _ hv e⟩

theorem mapHom {M : Alg S A} {N : Alg S B} {f : A → B} (hf : AlgHom M N f)
    {R : Set (I → A)} (H : SymmetricPower M I R) :
    SymmetricPower N I ((fun x => f ∘ x) '' R) := by
  refine ⟨H.ne.image _,?_,?_⟩
  · intro s v hv
    choose x hx eqn using hv
    refine ⟨_,H.closed s x hx,funext (fun j => ?_)⟩
    exact (hf s _).trans (congrArg (N.op s) (funext (fun i => congrFun (eqn i) j)))
  · rintro _ ⟨x,hx,rfl⟩ e
    exact ⟨_,H.perm _ hx e,rfl⟩

theorem coordinate_range {M : Alg S A} {R : Set (I → A)} (H : SymmetricPower M I R)
    (j : I) : IsSubuniverse M {a | ∃ x ∈ R, x j = a} ∧
      ∃ x ∈ R, ∀ l, ∃ y ∈ R, y j = x l := by
  classical
  constructor
  · intro s x hx
    choose y hy g using hx
    exact ⟨_,H.closed s y hy,congrArg (M.op s) (funext g)⟩
  · obtain ⟨x,hx⟩ := H.ne
    exact ⟨x,hx,fun l => ⟨x ∘ Equiv.swap j l,H.perm x hx _,by simp⟩⟩

end SymmetricPower
end ZhukCSP
