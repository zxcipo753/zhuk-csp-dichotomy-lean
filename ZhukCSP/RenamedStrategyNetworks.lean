import ZhukCSP.ExteriorStrategy

namespace ZhukCSP

/-- Each child table is a whole renamed parent table. The section can vary
by row, so fresh private variables from two occurrences stay independent. -/
structure RenamedRows (net : J → Table V A) (child : L → Table W A) (f : W → V) where
  origin : L → J
  site : L → V → W
  sectionAt : ∀ l v, f (site l v) = v
  table : ∀ l, child l = (net (origin l)).renameOn (site l)

namespace RenamedRows

variable {J L V W A : Type} [Fintype W] [Fintype A] {net : J → Table V A}
    {child : L → Table W A} {f : W → V} (R : RenamedRows net child f)

include R

noncomputable def covering (D : Domains V A) : ExpandedCover net D child (variableDomains f D) where
  parent := f
  domain _ _ := mem_variableDomains
  row l := by
    rw [R.table l]
    refine .weak (R.origin l) id (fun i => R.sectionAt l _) (fun i j eqn => ?_) (fun t ht => ?_)
    · change f (R.site l _) = f (R.site l _) at eqn
      simp only [R.sectionAt] at eqn
      exact congrArg (R.site l) eqn
    · refine ⟨ht.1,fun j => mem_variableDomains.mpr ((R.sectionAt l _).symm ▸ ht.2.1 j),?_⟩
      intro i j eqn
      apply ht.2.2
      change R.site l _ = R.site l _ at eqn
      exact (R.sectionAt l _).symm.trans ((congrArg f eqn).trans (R.sectionAt l _))

theorem compatible {S : StrategyStage V A m} (cl : ∀ r, (net r).CompatibleOn S.domains S.op) (l : L) :
    (child l).CompatibleOn (StrategyStage.onVars f S).domains (StrategyStage.onVars f S).op := by
  rw [R.table l]
  let q := net (R.origin l)
  let cv (v : V) (a : DomainAt (StrategyStage.onVars f S).domains (R.site l v)) : DomainAt S.domains v :=
    ⟨a.val,(congrArg (fun z => (z,a.val) ∈ S.domains) (R.sectionAt l v)).mp (mem_variableDomains.mp a.property)⟩
  intro x hx
  have transport (d v : V) (eqn : d = v) (a : Fin (m+2) → DomainAt S.domains d)
      (b : Fin (m+2) → DomainAt S.domains v) (same : ∀ i, (a i).val = (b i).val) :
      (S.op d a).val = (S.op v b).val := by
    subst v
    rw [show a = b from funext fun i => Subtype.ext (same i)]
  have e (v) (a : Fin (m+2) → DomainAt (StrategyStage.onVars f S).domains (R.site l v)) :
      (((StrategyStage.onVars f S).op (R.site l v)) a).val = (S.op v (fun i => cv v (a i))).val :=
    transport _ _ (R.sectionAt l v) _ _ (fun _ => rfl)
  have he := funext (fun i : Fin q.arity => e (q.scope i) (fun k => x k i))
  exact (congrArg (· ∈ q.rows) he).mpr (cl _ (fun k i => cv _ (x k i)) hx)

theorem oneOn {S : StrategyStage V A m} (h : S.OneOn net) : (StrategyStage.onVars f S).OneOn child :=
  ⟨(R.covering _).oneConsistent h.1,fun v => by
    obtain ⟨a,ha⟩ := h.2.1 (f v); exact ⟨a,mem_variableDomains.mpr ha⟩,R.compatible h.2.2⟩

theorem liftPrefix {S T : StrategyStage V A m} (p : StrategyStage.Prefix (StrategyStage.OneOn net) S T) :
    StrategyStage.Prefix (StrategyStage.OneOn child) (StrategyStage.onVars f S) (StrategyStage.onVars f T) := by
  classical
  induction p with
  | nil S h => exact .nil _ (R.oneOn h)
  | @cons S T F h e tail ih =>
    refine .cons (R.oneOn h) ⟨e.toInside.onVars f,e.kind,fun v => ?_⟩ ih
    let iso := (StrategyStage.variableCover f S.domains).domainEquiv (S := S) v
    have hom : AlgHom (singleAlg ((StrategyStage.onVars f S).op v)) (singleAlg (S.op (f v))) iso := fun _ _ => rfl
    have eqn : domainFiber (StrategyStage.onVars f S).domains (StrategyStage.onVars f T).domains v =
        iso ⁻¹' domainFiber S.domains T.domains (f v) := Set.ext fun _ => mem_variableDomains
    obtain ⟨a,ha⟩ := tail.first.2.1 (f v)
    rw [eqn]
    exact StrategyStage.domainBlock_preimage_onto ((StrategyStage.onVars f S).special _) (S.special _)
      hom iso.surjective (e.typed _) ⟨⟨a,e.subset ha⟩,ha⟩

end RenamedRows
end ZhukCSP
