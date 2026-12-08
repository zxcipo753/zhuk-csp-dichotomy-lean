import ZhukCSP.RankedSafeRestriction
import ZhukCSP.MixedCaseTwoLifting

namespace ZhukCSP

theorem OneConsistent.of_same_columns {net : J → Table V A} {D E : Domains V A}
    (one : OneConsistent net D) (same : ∀ r i a, ((net r).scope i,a) ∈ D ↔ ((net r).scope i,a) ∈ E) :
    OneConsistent net E := by
  rintro ⟨v,a⟩ ha r i e
  change (net r).scope i = v at e
  subst v
  obtain ⟨x,h,hi⟩ := one _ ((same r i a).mpr ha) r i rfl
  exact ⟨x,⟨h.1,fun j => (same r j _).mp (h.2.1 j),h.2.2⟩,hi⟩

namespace StrategyStage

variable {J V A : Type} [Fintype A] {S : StrategyStage V A m}

abbrev assignmentRows (N : J → Table V A) : Set (V → A) := {s | ∀ r, (N r).Satisfied s}

def classBox (S : StrategyStage V A m) (s : ∀ v, DomainAt S.domains v) :=
  fun v => {a | (primeKernel (S.op v)).r a (s v)}

def classStep (S : StrategyStage V A m) (s : ∀ v, DomainAt S.domains v)
    (bf : ∀ v, BinaryFree (singleAlg (S.op v))) : MinimalDomainStep S (boxDomains S.domains (S.classBox s)) where
  kind := .linear
  subset := by classical exact Finset.filter_subset ..
  binaryFree := fun _ => bf
  centerFree := by intro h; cases h
  minimal v := by
    have e : domainFiber S.domains (boxDomains S.domains (S.classBox s)) v = S.classBox s v :=
      Set.ext fun a => mem_boxDomains a
    rw [e]
    exact (minimal_linear_iff_class (S.special _).1.2.1 _ ((primeKernel _).refl _)).mpr rfl

/-- A network uses only its occurring columns. If a pinned exterior
assignment meets those columns, values on private interior variables
can be chosen independently in their inhabited new domains. -/
theorem exterior_linear_box {net : J → Table V A} (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (one : OneConsistent net S.domains) {s : V → A} (sol : NetworkSolution net S.domains s)
    (bf : ∀ v, BinaryFree (singleAlg (S.op v))) {B : ∀ v, Set (DomainAt S.domains v)}
    (live : ∀ v, (B v).Nonempty) {O : Set V} (exposed : ∀ r i, (net r).scope i ∈ O)
    (vis : ∀ v ∈ O, B v = S.classBox (fromTuple s sol.1) v) :
    OneConsistent net (boxDomains S.domains B) ∧
      ∃ t, NetworkSolution net (boxDomains S.domains B) t ∧ ∀ v ∈ O, t v = s v := by
  classical
  let a := fromTuple s sol.1
  let E := boxDomains S.domains (S.classBox a)
  have pin (v) : a v ∈ S.classBox a v := (primeKernel _).refl _
  have solE : NetworkSolution net E s := ⟨fun v => (mem_boxDomains (a v)).mpr (pin v),sol.2⟩
  have cols (r) (i : Fin (net r).arity) (b : A) : ((net r).scope i,b) ∈ E ↔
      ((net r).scope i,b) ∈ boxDomains S.domains B := by
    by_cases old : ((net r).scope i,b) ∈ S.domains
    · let d : DomainAt S.domains ((net r).scope i) := ⟨b,old⟩
      exact (mem_boxDomains d).trans ((vis _ (exposed r i)) ▸ (mem_boxDomains d).symm)
    · exact ⟨fun h => (old ((Finset.mem_filter.mp h).1)).elim,fun h => (old ((Finset.mem_filter.mp h).1)).elim⟩
  choose b hb using live
  let t (v : V) := if v ∈ O then a v else b v
  have fit (v : V) : t v ∈ B v := by
    dsimp [t]; split
    · next h => exact (vis _ h).symm ▸ pin v
    · exact hb v
  have agree (v) (h : v ∈ O) : (t v).val = s v := by simp [t,h,a,fromTuple]
  refine ⟨((S.classStep a bf).oneConsistent cl one solE).of_same_columns cols,
    fun v => (t v).val,⟨fun v => (mem_boxDomains _).mpr (fit v),fun r => ?_⟩,agree⟩
  change ((fun v => (t v).val) ∘ (net r).scope) ∈ _
  rw [show ((fun v => (t v).val) ∘ (net r).scope) = s ∘ (net r).scope from
    funext fun i => agree _ (exposed r i)]
  exact sol.2 r

end StrategyStage
end ZhukCSP
