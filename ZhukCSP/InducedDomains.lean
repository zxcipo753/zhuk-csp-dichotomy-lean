import ZhukCSP.StrategyBoxes

namespace ZhukCSP

def domainIncl {D E : Domains V A} (le : E ⊆ D) (v : V) (a : DomainAt E v) : DomainAt D v :=
  ⟨a.val,le a.property⟩

theorem domainIncl_injective {D E : Domains V A} (le : E ⊆ D) (v : V) :
    Function.Injective (domainIncl le v) := fun _ _ h => Subtype.ext (congrArg (Subtype.val : DomainAt D v → A) h)

def inducedOp {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m} (le : E ⊆ D)
    (closed : ∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D E v)) (v : V) : Op (DomainAt E v) m :=
  fun x => ⟨(w v (domainIncl le v ∘ x)).val,closed v () _ (fun i => (x i).property)⟩

theorem domainIncl_hom {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m} (le : E ⊆ D)
    (closed : ∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D E v)) (v : V) :
    AlgHom (singleAlg (inducedOp le closed v)) (singleAlg (w v)) (domainIncl le v) := fun _ _ => rfl

theorem special_wnu_of_injective {w : Op A m} {v : Op B m} {f : A → B}
    (hf : AlgHom (singleAlg w) (singleAlg v) f) (inj : Function.Injective f) (hv : SpecialWNU v) :
    SpecialWNU w := by
  have law (x) : f (w x) = v (f ∘ x) := hf () x
  refine ⟨⟨hv.1.1,fun a => inj ((law _).trans (hv.1.2.1 (f a))),?_⟩,?_⟩
  · intro a b i j; apply inj
    simp only [law,map_spike]; exact hv.1.2.2 _ _ _ _
  · intro a b i; apply inj
    simp only [law,map_spike]; exact hv.2 _ _ _

theorem Table.compatible_induced {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (q : Table V A) (h : q.CompatibleOn D w) (le : E ⊆ D)
    (closed : ∀ v, IsSubuniverse (singleAlg (w v)) (domainFiber D E v)) :
    q.CompatibleOn E (inducedOp le closed) :=
  fun x hx => h (fun k j => domainIncl le (q.scope j) (x k j)) hx

/-- For an inhabited value component, each root fiber is a class of its
own walk congruence. The representatives can be taken in a one-consistent
subdomain that meets the component at the anchor. -/
theorem component_as_class [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w) (cc : CycleConsistent net D)
    {u a v} (c : DomainAt D v) (hc : c.val ∈ componentPart net D (u,a) v) (b : DomainAt D v) :
    b.val ∈ componentPart net D (u,a) v ↔ (valueCongruence cl cc v).r b c := by
  obtain ⟨p,hp⟩ := hc
  constructor
  · rintro ⟨q,hq⟩; exact connectedValues_trans ⟨q.reverse,q.connects_reverse hq⟩ ⟨p,hp⟩
  · rintro ⟨q,hq⟩; exact connectedValues_trans ⟨p,hp⟩ ⟨q.reverse,q.connects_reverse hq⟩

theorem component_fiber_closed [Fintype A] {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (cl : ∀ r, (net r).CompatibleOn D w) (cc : CycleConsistent net D)
    (hw : ∀ v, SpecialWNU (w v)) (u : V) (a : DomainAt D u) (v : V) (p : Nonempty (Walk net u v)) :
    IsSubuniverse (singleAlg (w v)) (domainFiber D (restrictDomains D (componentPart net D (u,a.val))) v) := by
  classical
  have eqn : domainFiber D (restrictDomains D (componentPart net D (u,a.val))) v =
      {b : DomainAt D v | b.val ∈ componentPart net D (u,a.val) v} :=
    Set.ext (fun b => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨b.property,h⟩⟩)
  rw [eqn]; exact component_subuniverse cl cc (fun v => (hw v).1.2.1) a p

end ZhukCSP
