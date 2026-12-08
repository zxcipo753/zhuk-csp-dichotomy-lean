import ZhukCSP.StrategyVariableDomains
import ZhukCSP.AffineJointStep

namespace ZhukCSP

variable {V A J : Type} {N : J → Table V A} {O : Set V}

/-- The same tables on the subtype containing their columns. -/
def scopeNetwork (used : ∀ r i, (N r).scope i ∈ O) (r : J) : Table O A :=
  ⟨(N r).arity,fun i => ⟨(N r).scope i,used r i⟩,(N r).rows⟩

noncomputable def scopeCover [Fintype O] [Fintype A] (used : ∀ r i, (N r).scope i ∈ O)
    (D : Domains V A) : ExpandedCover N D (scopeNetwork used) (variableDomains (Subtype.val : O → V) D) where
  parent := Subtype.val
  domain _ _ := mem_variableDomains
  row r := .weak r id (fun _ => rfl) (fun _ _ e => Subtype.ext e)
    (fun _ ht => ⟨ht.1,fun i => mem_variableDomains.mpr (ht.2.1 i),
        fun i j h => ht.2.2 i j (congrArg Subtype.val h)⟩)

theorem scope_solution_iff [Fintype O] [Fintype A] (used : ∀ r i, (N r).scope i ∈ O)
    {D : Domains V A} (live : ∀ v, ∃ a, (v,a) ∈ D) :
    (∃ t, NetworkSolution (scopeNetwork used) (variableDomains (Subtype.val : O → V) D) t) ↔
    ∃ t, NetworkSolution N D t := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    choose a ha using live
    let z (v : V) := if h : v ∈ O then t ⟨v,h⟩ else a v
    have eqn (v : O) : z v.val = t v := dite_eq_left v.property
    refine ⟨z,⟨fun v => ?_,fun r => ?_⟩⟩
    · by_cases h : v ∈ O
      · exact (eqn ⟨v,h⟩).symm ▸ mem_variableDomains.mp (ht.1 ⟨v,h⟩)
      · simpa only [z,dite_eq_right h] using ha v
    · change z ∘ (N r).scope ∈ _
      rw [show z ∘ (N r).scope = t ∘ (scopeNetwork used r).scope from
        funext fun i => eqn ⟨_,used r i⟩]
      exact ht.2 r
  · rintro ⟨t,ht⟩
    exact ⟨_,(scopeCover used D).solution ht⟩

namespace StrategyStage

variable [Fintype A] [Fintype O] {S T : StrategyStage V A m}

theorem scope_compatible (used : ∀ r i, (N r).scope i ∈ O)
    (cl : ∀ r, (N r).CompatibleOn S.domains S.op) (r : J) :
    (scopeNetwork used r).CompatibleOn (onVars Subtype.val S : StrategyStage O A m).domains
      (onVars Subtype.val S).op := by
  intro x hx
  exact cl r (fun k i => ⟨(x k i).val,(mem_variableDomains (f := (Subtype.val : O → V)) (v := ⟨_,used r i⟩)).mp (x k i).property⟩) hx

/-- On the exterior, the private projections disappear and the affine step
is exactly the pullback of the coordinate-minimal class step. -/
theorem exterior_class_domains (sub : T.Inside S) (s : ∀ v, DomainAt S.domains v)
    (agree : ∀ v : O, domainFiber S.domains T.domains v.val = S.classBox s v.val) :
    variableDomains (Subtype.val : O → V) T.domains =
      variableDomains (Subtype.val : O → V) (boxDomains S.domains (S.classBox s)) := by
  classical
  ext ⟨v,a⟩
  rw [mem_variableDomains,mem_variableDomains]
  by_cases h : (v.val,a) ∈ S.domains
  · let b : DomainAt S.domains v.val := ⟨a,h⟩
    exact ((congrArg (b ∈ ·) (agree v)).to_iff).trans (mem_boxDomains b).symm
  · exact ⟨fun hh => (h (sub.subset hh)).elim,fun hh => (h ((Finset.mem_filter.mp hh).1)).elim⟩

noncomputable def exterior_class_step (sub : T.Inside S) (s : ∀ v, DomainAt S.domains v)
    (bf : ∀ v, BinaryFree (singleAlg (S.op v)))
    (agree : ∀ v : O, domainFiber S.domains T.domains v.val = S.classBox s v.val) :
    (onVars Subtype.val S : StrategyStage O A m).MinimalDomainStep (variableDomains Subtype.val T.domains) :=
  (exterior_class_domains sub s agree).symm ▸ (S.classStep s bf).onVars Subtype.val

end StrategyStage
end ZhukCSP
