import ZhukCSP.PCNetworkGluing
import ZhukCSP.InhabitedMinimalReductions

namespace ZhukCSP

variable {J V A L W : Type} [Fintype A] {net : J → Table V A} {child : L → Table W A}
    {S : StrategyStage V A m} {E : Domains V A}

theorem ProjectedColumns.pc_linked [Fintype W] (P : ProjectedColumns net child)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (one : OneConsistent net S.domains) {F}
    (M : (P.formulas cl).Model E F) (red : StrategyStage.MinimalDomainStep S E) (kind : red.kind = .pc)
    (cc : CycleConsistent (P.tables S.domains) (P.domains S.domains))
    (linked : InstanceLinked (P.tables S.domains) (P.domains S.domains))
    {s} (sol : NetworkSolution child F s) : InstanceLinked child F := by
  intro v occurs a b ha hb
  obtain ⟨p,all⟩ := universal_walk cc (u := v) ⟨.nil v⟩
  let q := P.forgetPath S.domains p
  let X := (P.formulas cl).path q
  have full (c d) (hc : (P.parent v,c) ∈ S.domains) (hd : (P.parent v,d) ∈ S.domains) :
      X.Connects S.domains c d := (P.forgetPath_correct cl _ p c d).mpr
    (all c d (linked v occurs c d (P.domain_iff.mpr hc) (P.domain_iff.mpr hd)))
  have covered := (P.formulas cl).path_covered (fun k => StrategyStage.OccurrenceFormula.atom_covered cl one (P.origin k)) q
  obtain ⟨x,hx,l,r⟩ := ((P.formulas cl).path_correct M q _ _).mpr (q.solution_connects sol)
  exact ⟨q,((P.formulas cl).path_correct M q a b).mp (X.pc_full red kind (covered.box_pc red kind hx)
    full ⟨x,hx,l,r⟩ ((M.dom _ _).mp ha) ((M.dom _ _).mp hb))⟩

namespace StrategyStage

theorem MinimalDomainStep.pc_irreducible [Fintype V] (red : MinimalDomainStep S E) (kind : red.kind = .pc)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) {s} (sol : NetworkSolution net E s) : Irreducible net E := by
  classical
  intro W L _ _ child F projected
  obtain ⟨f,dom,row⟩ := projected
  choose r cols scope valid using row
  let P : ProjectedColumns net child := ⟨f,r,cols,scope⟩
  have M : (P.formulas cl).Model E F := ⟨dom,fun k t => (valid k t).trans (P.rows_iff cl)⟩
  have childSat : NetworkSolution child F (s ∘ f) := by
    refine ⟨fun v => (dom _ _).mpr (sol.1 _),fun k => ((valid k _).mpr ?_).1⟩
    exact ⟨s ∘ (net (r k)).scope,⟨sol.2 _,fun _ => sol.1 _,fun _ _ e => congrArg s e⟩,
      funext (fun i => congrArg s (scope k i))⟩
  have proj := P.is_projected S.domains
  rcases irr _ _ _ _ proj with frag | linked | subdirect
  · exact .inl frag
  · obtain ⟨G⟩ := projected_is_cover proj
    exact .inr (.inl (P.pc_linked cl cc.1 M red kind (G.cycleConsistent cc) linked childSat))
  · right; right
    let Y := (P.formulas cl).allRows
    have shared (v) (a) (ha : (f v,a) ∈ S.domains) : ∃ x, Y.Holds S.domains x ∧ x (.inl v) = a := by
      obtain ⟨t,h,e⟩ := subdirect v a (P.domain_iff.mpr ha)
      have rows (k) := (P.valid_tables S.domains k _).mp
        (show (P.tables S.domains k).Valid (P.domains S.domains) (t ∘ (child k).scope) from
          ⟨h.2 k,fun _ => h.1 _,fun _ _ eqn => congrArg t eqn⟩)
      obtain ⟨x,hx,ex⟩ := P.solution_rows rows (fun w => P.domain_iff.mp (h.1 w)) cl
      exact ⟨x,hx,(ex v).trans e⟩
    obtain ⟨z,hz,_⟩ := ((P.formulas cl).assignment_iff M _).mp childSat
    have pc := (P.formulas cl).pc_allRows red kind (fun k => OccurrenceFormula.atom_covered cl cc.1 (P.origin k)) shared hz
    intro v a ha
    have onto : Function.Surjective (Y.coord (.inl v) (v := f v) rfl) := by
      intro b; obtain ⟨x,hx,e⟩ := shared v b.val b.property
      exact ⟨Y.witness (fun _ h => h) hx,Subtype.ext e⟩
    obtain ⟨x,hx,e⟩ := Y.reduced_coord red kind pc _ rfl onto ⟨Y.witness red.subset hz,hz.2⟩ ((dom _ _).mp ha)
    exact ⟨Y.values x ∘ Sum.inl,((P.formulas cl).assignment_iff M _).mpr
      ⟨Y.values x,⟨x.property,hx⟩,fun _ => rfl⟩,e⟩

/-- Lemma 8.6 for all four types. The reduced assignment is used as the
inhabitation witness. The conclusion quantifies over all closed walks
and over all projected instances with fresh private row witnesses. -/
theorem zhuk_8_6 [Fintype V] (red : MinimalDomainStep S E)
    (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (cc : CycleConsistent net S.domains)
    (irr : Irreducible net S.domains) {s} (sol : NetworkSolution net E s) :
    CycleConsistent net E ∧ Irreducible net E := by
  by_cases kind : red.kind = .pc
  · exact ⟨(NetworkFormulas.direct cl).pc_cycles red kind (fun r => OccurrenceFormula.atom_covered cl cc.1 r)
      (NetworkFormulas.direct_model cl _) (NetworkFormulas.direct_model cl _) cc
      (red.oneConsistent cl cc.1 sol) sol,red.pc_irreducible kind cl cc irr sol⟩
  · exact zhuk_8_6_nonpc red kind cl cc irr sol

end StrategyStage
end ZhukCSP
