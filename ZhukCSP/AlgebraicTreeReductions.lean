import ZhukCSP.LocalTreeHistories

namespace ZhukCSP.Simplified

variable {J : Type} [Fintype J] [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}

/-- The greatest one-consistent restriction of any closed box is again
a closed box. The same occurrence tree realizes each surviving value. -/
theorem enforce_closed_box (cl : ∀ r, (net r).CompatibleOn D w) (B : ∀ v, Set (DomainAt D v))
    (closed : ∀ v, IsSubuniverse (singleAlg (w v)) (B v)) (v : V) :
    IsSubuniverse (singleAlg (w v)) (domainFiber D (enforce net (boxDomains D B)) v) := by
  obtain ⟨t,eval⟩ := enforce_tree_domains net (boxDomains D B) v
  have eqn : domainFiber D (enforce net (boxDomains D B)) v =
      SupportTree.coord t.root t.label_root '' t.box B :=
    (Set.ext fun (a : DomainAt D v) => eval a.val).trans (t.box_root_image B)
  rw [eqn]
  apply image_closed (t.coord_hom cl t.root t.label_root)
  exact fun s z hz p => closed (t.label p) s _ (fun i => hz i p)

/-- Lemma 35 with maximality quantified only over algebraic reductions
of the starting box. Equality with the greatest unrestricted pruning gives
the literal tree representation even for an empty fibre. -/
theorem maximal_algebraic_tree_reduction (cl : ∀ r, (net r).CompatibleOn D w)
    (B : ∀ v, Set (DomainAt D v)) (closed : ∀ v, IsSubuniverse (singleAlg (w v)) (B v))
    {E : Domains V A} (maximal : Maximal (fun F => F ⊆ boxDomains D B ∧ OneConsistent net F ∧
      ∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D F v)) E) :
    E = enforce net (boxDomains D B) ∧ ∀ v, ∃ t : SupportTree net v, ∀ a, (v,a) ∈ E ↔
      ∃ s, t.Realizes (boxDomains D B) s ∧ s t.root = a := by
  have spec := enforce_spec net (boxDomains D B)
  have sub := spec.2.2 E maximal.1.1 maximal.1.2.1
  have eqn := Finset.Subset.antisymm sub (maximal.2 ⟨spec.1,spec.2.1,enforce_closed_box cl B closed⟩ sub)
  refine ⟨eqn,fun v => ?_⟩
  obtain ⟨t,h⟩ := enforce_tree_domains net (boxDomains D B) v
  exact ⟨t,fun a => eqn ▸ ((h a).trans (t.holds_iff_realizes a))⟩

end ZhukCSP.Simplified
