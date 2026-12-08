import ZhukCSP.ProjectedParents

namespace ZhukCSP.ProjectedColumns

variable {J V A L W : Type} [Fintype W] [Fintype A] {net : J → Table V A} {child : L → Table W A}
    {S : StrategyStage V A m} (P : ProjectedColumns net child)

def forgetPath (D : Domains V A) {u : W} : {v : W} → Walk (P.tables D) u v → Walk child u v
  | _, .nil _ => .nil _
  | _, .step r i j p => Walk.step (net := child) r i j (forgetPath D p)
termination_by structural _ p => p

theorem forgetPath_correct (cl : ∀ r, (net r).CompatibleOn S.domains S.op)
    (D : Domains V A) {u v} (p : Walk (P.tables D) u v) (a b : A) :
    ((P.formulas cl).path (P.forgetPath D p)).Connects D a b ↔ p.Connects (P.domains D) a b := by
  induction p generalizing b with
  | nil => exact (StrategyStage.PathFormula.point_connects D a b).trans (and_congr_right' P.domain_iff.symm)
  | step r i j p ih =>
    change (((P.formulas cl).path (P.forgetPath D p)).join ((P.formulas cl).edge r i j)).Connects D a b ↔ _
    apply (StrategyStage.PathFormula.join_connects ((P.formulas cl).path (P.forgetPath D p))
      ((P.formulas cl).edge r i j) D a b).trans
    constructor
    · rintro ⟨c,h,g⟩
      obtain ⟨t,ht,l,rfl⟩ := ((P.formulas cl).edge_connects ..).mp g
      exact ⟨t,(P.valid_tables ..).mpr ((P.rows_iff cl).mpr ht),l ▸ (ih c).mp h,rfl⟩
    · rintro ⟨t,ht,h,rfl⟩
      exact ⟨_,(ih _).mpr h,((P.formulas cl).edge_connects ..).mpr
        ⟨t,(P.rows_iff cl).mp ((P.valid_tables ..).mp ht),rfl,rfl⟩⟩

/-- A single old walk connects every pair on a linked variable. Its row
formula has full binary output, and the same walk connects every reduced pair. -/
theorem reduced_linked (cl : ∀ r, (net r).CompatibleOn S.domains S.op) {E F}
    (M : (P.formulas cl).Model E F) (red : StrategyStage.MinimalDomainStep S E) (nk : red.kind ≠ .pc)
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
  have witness : X.Connects E (s v) (s v) := ((P.formulas cl).path_correct M q _ _).mpr (q.solution_connects sol)
  exact ⟨q,((P.formulas cl).path_correct M q a b).mp (X.reduced_full red nk full ⟨_,_,witness⟩
    ((M.dom _ _).mp ha) ((M.dom _ _).mp hb))⟩

end ZhukCSP.ProjectedColumns
