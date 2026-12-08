import ZhukCSP.UniformStrongSteps
import ZhukCSP.MinimalStrategies

namespace ZhukCSP

/-- A fixed target is a PC block in every current fiber and every current
support tree has a realization inside it. The target may extend outside the
current domains after a descent. -/
structure PCTrace [Finite A] (net : J → Table V A) (D : Domains V A)
    (w : ∀ v, Op (DomainAt D v) m) (target : Domains V A) : Prop where
  typed : ∀ v, PCSubuniverse (w v) (domainFiber D target v)
  trees : ∀ v (t : SupportTree net v), (t.box (domainFiber D target)).Nonempty

theorem PCTrace.of_reduction [Finite A] {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (seed : StrategyReduction net D (fun v => PCSubuniverse (w v)) E) :
    PCTrace net D w E := by
  refine ⟨seed.typed,fun v t => ?_⟩
  obtain ⟨a,ha⟩ := seed.inhabited (t.label t.root)
  obtain ⟨s,h,_⟩ := t.extend_inside seed.subset seed.one t.root ha
  exact ⟨s,h⟩

theorem SupportTree.realizes_inside_iff {net : J → Table V A} {D F : Domains V A} (le : F ⊆ D)
    {v} (t : SupportTree net v) (s : t.Pos → A) :
    t.Realizes F s ↔ t.Realizes D s ∧ ∀ i, (t.label i,s i) ∈ F := by
  classical
  let P (v : V) : Set A := {a | (v,a) ∈ F}
  have eqn : restrictDomains D P = F := by
    ext ⟨j,a⟩
    simp only [restrictDomains,Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨le h,h⟩⟩
  have h := t.realizes_restrict (D := D) P s
  rw [eqn] at h; exact h

theorem PCTrace.descend [Fintype A] [DecidableEq A] [DecidableEq V]
    {net : J → Table V A} {D F T : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (trace : PCTrace net D w T) (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (le : F ⊆ D) (oc : OneConsistent net F) (inh : ∀ v, ∃ a, (v,a) ∈ F)
    (step : StrongStep w (domainFiber D F)) :
    PCTrace net F (inducedOp le (fun v => (step.at_domain v).closed)) T := by
  classical
  let closed := fun v => (step.at_domain v).closed
  constructor
  · intro v
    obtain ⟨a,ha⟩ := inh v
    let : Nonempty (DomainAt F v) := ⟨⟨a,ha⟩⟩
    have range : Set.range (domainIncl le v) = domainFiber D F v :=
      Set.ext (fun b => ⟨fun ⟨y,e⟩ => (congrArg (fun z : DomainAt D v => (v,z.val) ∈ F) e).mp y.property,
        fun h => ⟨⟨b.val,h⟩,Subtype.ext rfl⟩⟩)
    have h : AbsorberOrCenter (w v) (Set.range (domainIncl le v)) := range.symm ▸ step.at_domain v
    exact pc_trace_on_strong (hw v) (domainIncl_hom le closed v) h (trace.typed v)
  · intro v t
    let := Fintype.ofFinite t.Pos
    obtain ⟨a,ha⟩ := inh (t.label t.root)
    obtain ⟨s,hs,_⟩ := t.extend_inside le oc t.root ha
    obtain ⟨old,ho⟩ := trace.trees v t
    obtain ⟨z,hz,hit⟩ := strong_meets_pc_pins (t.strong_box one cl hw step ⟨s,hs⟩) ⟨s,hs⟩
      (fun p => hw (t.label p)) (fun p => trace.typed (t.label p)) (fun p => t.coord_hom cl p rfl)
      (fun p => t.coord_onto one p rfl) old ho
    have real := (t.realizes_inside_iff le _).mpr ⟨z.property,hz⟩
    exact ⟨SupportTree.realization real,hit⟩

/-- Once the strong steps stop, the PC projection theorem converts the
tree invariant into the final minimal PC reduction below the fixed target. -/
theorem PCTrace.finish {J : Type} [Fintype J] [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {net : J → Table V A} {D T : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (trace : PCTrace net D w T) (cc : CycleConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (hw : ∀ v, SpecialWNU (w v)) (cf : ∀ v, CenterFree (w v)) (bf : ∀ v, BinaryFree (singleAlg (w v))) :
    ∃ F ⊆ T, StrategyReduction net D (fun v => PCSubuniverse (w v)) F ∧ ∀ v, Minimal
      (fun B : Set (DomainAt D v) => B.Nonempty ∧ PCSubuniverse (w v) B) (domainFiber D F v) := by
  classical
  let C := domainFiber D T
  have red : StrategyReduction net D (fun v => PCSubuniverse (w v)) (enforce net (boxDomains D C)) := by
    apply enforce_box_reduction C; intro v t
    obtain ⟨x,h⟩ := trace.trees v t
    exact t.pc_box_projection cc.1 cl hw cf bf trace.typed (fun p q => ⟨x,h p,h q⟩)
  obtain ⟨F,le,h,minimal⟩ := minimal_pc_strategy cc cl hw cf bf red
  refine ⟨F,fun p hp => ?_,h,minimal⟩
  obtain ⟨b,hb,e⟩ := (Finset.mem_filter.mp ((enforce_spec ..).1 (le hp))).2
  exact (Prod.ext rfl e : (p.1,b.val) = p) ▸ hb

end ZhukCSP
