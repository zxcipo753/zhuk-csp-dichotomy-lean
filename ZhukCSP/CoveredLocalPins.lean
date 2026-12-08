import ZhukCSP.CrucialCoverAlternative

namespace ZhukCSP.Simplified

/-- A variable can be changed freely if it has no occurrence. In
particular a satisfiable network with no incidences has subdirect solutions. -/
theorem incidence_of_missing_solution {net : J → Table V A} {D : Domains V A}
    (sat : ∃ s, NetworkSolution net D s) (missing : ¬ SolutionsSubdirect net D) :
    ∃ r : J, Nonempty (Fin (net r).arity) := by
  classical
  by_contra no
  obtain ⟨s,sol⟩ := sat
  apply missing
  intro v a ha
  let u := Function.update s v a
  refine ⟨u,⟨fun j => ?_,fun r => ?_⟩,Function.update_self ..⟩
  · by_cases e : j = v
    · subst j; simpa [u] using ha
    · simpa [u,Function.update_of_ne e] using sol.1 j
  · have eqn : u ∘ (net r).scope = s ∘ (net r).scope := funext fun i => (no ⟨r,⟨i⟩⟩).elim
    exact (congrArg (· ∈ (net r).rows) eqn).mpr (sol.2 r)

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}

/-- In the cover branch the connected component rules out even a solution
of the covering itself in the pulled-back parent box. -/
theorem cover_forbids_parent_solution (F : CompatibleCover net S) (Ω : Set F.Rows)
    (H : RectangularIncidences (fun r : Ω => F.child r.val) F.domains F.map.stage.op)
    (cc : CycleConsistent net S.domains) (conn : ConnectedIncidences H)
    (linked : InstanceLinked (fun r : Ω => F.child r.val) F.domains)
    (missing : ¬ SolutionsSubdirect (fun r : Ω => F.child r.val) F.domains)
    (B U : ∀ v, Subalg (domainAlg S.special v)) (sub : ∀ v, (U v).elts ⊆ (B v).elts)
    (abs : ∀ v, Absorbing (algebra (B v).alg) (Subtype.val ⁻¹' (U v).elts) Set.univ)
    (old : ∃ x ∈ tableSolutions F.child F.domains, ∀ v, F.map.domainEquiv v (x v) ∈ (B (F.map.parent v)).elts)
    (crucial : CrucialRows F.child F.domains F.map.stage.op
      {x | ∀ v, F.map.domainEquiv v (x v) ∈ (U (F.map.parent v)).elts}) : False := by
  classical
  let _ := F.finiteVars
  let _ := Fintype.ofFinite F.Vars
  let e := F.map.domainEquiv
  let P v : Set (DomainAt F.domains v) := e v ⁻¹' (B (F.map.parent v)).elts
  have cl (v) : IsSubuniverse (singleAlg (F.map.stage.op v)) (P v) :=
    fun s x h => (B (F.map.parent v)).closed s (e v ∘ x) h
  let f (v) (a : P v) : (B (F.map.parent v)).alg := ⟨e v a.val,a.property⟩
  let T (v) := f v ⁻¹' (Subtype.val ⁻¹' (U (F.map.parent v)).elts)
  have ab (v) : Absorbing (singleAlg (subOp (cl v))) (T v) Set.univ := by
    have hom : AlgHom (singleAlg (subOp (cl v))) (algebra (B (F.map.parent v)).alg) (f v) := fun _ _ => rfl
    obtain ⟨n,hn⟩ := abs (F.map.parent v)
    exact ⟨n,preimage_absorbs hom hn⟩
  obtain ⟨s,sv,bs⟩ := old
  have sc : NetworkSolution F.child F.domains s.values := ⟨fun v => (s v).property,sv⟩
  have parent : ∃ x ∈ tableSolutions F.child F.domains, ∀ v, x v ∈ P v := ⟨s,sv,bs⟩
  have rewriteBox : {x : DomainAssignment F.domains | ∀ v, F.map.domainEquiv v (x v) ∈ (U (F.map.parent v)).elts} =
      {x | ∀ v, ∃ h : x v ∈ P v, (⟨x v,h⟩ : P v) ∈ T v} :=
    Set.ext fun x => ⟨fun h v => ⟨sub _ (h v),h v⟩,fun h v => (h v).choose_spec⟩
  obtain ⟨r,⟨i⟩⟩ := incidence_of_missing_solution ⟨_,sc.1,fun r : Ω => sc.2 r.val⟩ missing
  exact crucial_cover_excludes_linked_subinstance (F.map.oneConsistent cc.1) F.closed F.map.stage.special cl ab parent
    (rewriteBox ▸ crucial) Ω H ((F.onRows Ω).cycleConsistent cc) conn r i linked

/-- The cover alternative of 41 is impossible for an absorbing restriction
with a solution in the parent. Both boxes and the parent solution are
pulled back along the actual covering, independently at every copy. -/
theorem covered_absorbing_pin_contradiction (F : CompatibleCover net S) (Ω : Set F.Rows)
    (H : RectangularIncidences (fun r : Ω => F.child r.val) F.domains F.map.stage.op)
    (cc : CycleConsistent net S.domains) (conn : ConnectedIncidences H)
    (linked : InstanceLinked (fun r : Ω => F.child r.val) F.domains)
    (missing : ¬ SolutionsSubdirect (fun r : Ω => F.child r.val) F.domains)
    (B U : ∀ v, Subalg (domainAlg S.special v)) (sub : ∀ v, (U v).elts ⊆ (B v).elts)
    (abs : ∀ v, Absorbing (algebra (B v).alg) (Subtype.val ⁻¹' (U v).elts) Set.univ)
    (old : ∃ x ∈ tableSolutions net S.domains, ∀ v, x v ∈ (B v).elts)
    (crucial : CrucialRows F.child F.domains F.map.stage.op
      {x | ∀ v, F.map.domainEquiv v (x v) ∈ (U (F.map.parent v)).elts}) : False := by
  obtain ⟨x,sx,bx⟩ := old
  have sol := F.map.solution (s := x.values) ⟨fun v => (x v).property,sx⟩
  exact cover_forbids_parent_solution F Ω H cc conn linked missing B U sub abs
    ⟨fun v => (F.map.domainEquiv v).symm (x (F.map.parent v)),sol.2,fun v => bx _⟩ crucial

end ZhukCSP.Simplified
