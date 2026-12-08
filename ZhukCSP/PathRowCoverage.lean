import ZhukCSP.PCPathProjection
import ZhukCSP.ProjectedPathDescent

namespace ZhukCSP.StrategyStage

variable {V A W J : Type} {S : StrategyStage V A m}

def OccurrenceFormula.Covered (F : OccurrenceFormula S) := ∀ i a, (F.label i,a) ∈ S.domains →
  ∃ x, F.Holds S.domains x ∧ x i = a

theorem OccurrenceFormula.atom_covered {net : J → Table V A} (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (one : OneConsistent net S.domains) (r : J) : (OccurrenceFormula.atom (net r) (cl r)).Covered := by
  intro i a ha
  obtain ⟨x,h,e⟩ := one _ ha r i rfl
  exact ⟨x,OccurrenceFormula.atom_holds.mpr h,e⟩

theorem PathFormula.join_covered {u v w} (P : PathFormula S u v) (Q : PathFormula S v w)
    (left : P.Covered) (right : Q.Covered) : (P.join Q).Covered := by
  intro i a h
  cases i with
  | inl i =>
    obtain ⟨x,hx,ex⟩ := left i a h
    have sort := Q.start_label.trans P.finish_label.symm
    obtain ⟨y,hy,ey⟩ := right Q.start (x P.finish)
      ((congrArg (fun v => (v,x P.finish) ∈ S.domains) sort).mpr (hx.2 P.finish))
    exact ⟨Sum.elim x y,⟨⟨hx.1,hy.1,ey.symm⟩,Sum.rec hx.2 hy.2⟩,ex⟩
  | inr i =>
    obtain ⟨y,hy,ey⟩ := right i a h
    have sort := P.finish_label.trans Q.start_label.symm
    obtain ⟨x,hx,ex⟩ := left P.finish (y Q.start)
      ((congrArg (fun v => (v,y Q.start) ∈ S.domains) sort).mpr (hy.2 Q.start))
    exact ⟨Sum.elim x y,⟨⟨hx.1,hy.1,ex⟩,Sum.rec hx.2 hy.2⟩,ey⟩

theorem NetworkFormulas.path_covered {net : J → Table W A} {f : W → V} (P : NetworkFormulas S net f)
    (rows : ∀ r, (P.body r).Covered) {u v} (p : Walk net u v) : (P.path p).Covered := by
  induction p with
  | nil => exact fun _ a h => ⟨fun _ => a,⟨trivial,fun _ => h⟩,rfl⟩
  | step r i j _ ih => exact PathFormula.join_covered _ _ ih (rows r)

theorem OccurrenceFormula.Covered.box_pc [Fintype A] {F : OccurrenceFormula S} (h : F.Covered)
    {E} (red : MinimalDomainStep S E) (k : red.kind = .pc) {x} (hx : F.Holds E x) : F.BoxPC E := by
  apply F.pc_of_subdirect red k _ ⟨F.witness red.subset hx,hx.2⟩
  intro i a; obtain ⟨y,hy,e⟩ := h i a.val a.property
  exact ⟨F.witness (fun _ h => h) hy,Subtype.ext e⟩

theorem NetworkFormulas.pc_cycles [Fintype A] {net : J → Table W A} {f : W → V} (P : NetworkFormulas S net f)
    {E D F} (red : MinimalDomainStep S E) (kind : red.kind = .pc) (rows : ∀ r, (P.body r).Covered)
    (old : P.Model S.domains D) (newM : P.Model E F) (cc : CycleConsistent net D)
    (one : OneConsistent net F) {s} (sol : NetworkSolution net F s) : CycleConsistent net F := by
  refine ⟨one,fun u a ha p => (P.path_correct newM p a a).mp ?_⟩
  have seed := (P.path_correct newM p _ _).mpr (p.solution_connects sol)
  obtain ⟨x,hx,l,r⟩ := seed
  exact (P.path p).pc_diagonal red kind ((P.path_covered rows p).box_pc red kind hx)
    (fun b hb => (P.path_correct old p b b).mpr (cc.2 u b ((old.dom _ _).mpr hb) p))
    ⟨x,hx,l,r⟩ ((newM.dom _ _).mp ha)

end ZhukCSP.StrategyStage
