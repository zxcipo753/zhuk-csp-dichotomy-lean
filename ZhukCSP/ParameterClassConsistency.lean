import ZhukCSP.MinimalParameterClasses

namespace ZhukCSP.Simplified

theorem sfree_full {X : StrategyCarrier m} [Nonempty X] (free : SFree X) : SFree (Subalg.full X).alg := by
  let f (a : X) : (Subalg.full X).alg := ⟨a,trivial⟩
  have hom : X.Hom (Subalg.full X).alg f := fun _ _ => rfl
  rintro U ⟨y,hy⟩ ba cen
  have all := free (f ⁻¹' U) ⟨y.val,hy⟩ (preimage_absorbs hom ba) (central_preimage hom cen)
  exact Set.eq_univ_iff_forall.mpr fun x => Set.eq_univ_iff_forall.mp all x.val

variable {V J A : Type} [Fintype A] {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    {hw : ∀ v, SpecialWNU (w v)} (P : ∀ v, LinearQuotientChart (domainAlg hw v)) {net : J → Table V A}

/-- Lemma 31 for the joint parameter quotient in Theorem 44. On normalized
scopes every class box either misses a table or is a one-consistent mixed
strong reduction, with an actual minimal linear step at each variable. -/
theorem parameter_class_consistency [∀ v, Nonempty (DomainAt D v)]
    (cl : ∀ r, (net r).CompatibleOn D w) (one : OneConsistent net D)
    (distinct : ∀ r, Function.Injective (net r).scope) (free : ∀ v, SFree (domainAlg hw v))
    (q : (v : V) → (P v).group) :
    (∃ r, ¬ ∃ x ∈ (net r).typedRows D, ∀ i, (P ((net r).scope i)).classOf (x i) = q ((net r).scope i)) ∨
    ∃ C : ∀ v, Subalg (domainAlg hw v), (∀ v, Strong (C v) (Subalg.full (domainAlg hw v))) ∧
      (∀ v a, a ∈ (C v).elts ↔ (P v).classOf a = q v) ∧ OneConsistent net (boxDomains D (fun v => (C v).elts)) := by
  classical
  choose C minC cls using fun v => (P v).minimal_class (q v)
  let B v := Subalg.full (domainAlg hw v)
  have base : boxDomains D (fun v => (B v).elts) = D := by
    ext ⟨v,a⟩
    exact ⟨fun h => (Finset.mem_filter.mp h).1,fun h => (mem_boxDomains (⟨a,h⟩ : DomainAt D v)).mpr trivial⟩
  let E := boxDomains D (fun v => (C v).elts)
  rcases minimal_dividing_consistency hw cl one B C (fun v => .refl _) (base.symm ▸ one)
      (fun v => sfree_full (free v)) minC with ⟨r,miss⟩ | ok
  · left; refine ⟨r,fun ⟨x,hx,hq⟩ => miss ⟨fun i => (x i).val,hx,?_,?_⟩⟩
    · exact fun i => (mem_boxDomains _).mpr ((cls _ _).mpr (hq i))
    · exact fun i j e => congrArg (fun l => (x l).val) (distinct r e)
  · right; refine ⟨C,fun v => ?_,cls,ok⟩
    obtain ⟨U,e,multi⟩ := (minC v).1
    exact (Subalg.ext e : U = C v) ▸ multi.strong_root (.refl _)

end ZhukCSP.Simplified
