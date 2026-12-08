import ZhukCSP.ScopedJointStep

namespace ZhukCSP.StrategyStage

/-- Coordinatewise surjective homomorphisms give an alternative presentation
of a subdirect network. No map between distinct CSP variables is required. -/
structure DomainSurjections (S T : StrategyStage V A m) where
  map : ∀ v, DomainAt S.domains v → DomainAt T.domains v
  onto : ∀ v, Function.Surjective (map v)
  hom : ∀ v, AlgHom (singleAlg (S.op v)) (singleAlg (T.op v)) (map v)

namespace DomainSurjections

variable {A V J : Type} [Fintype A] {S T : StrategyStage V A m} (F : DomainSurjections S T)

omit [Fintype A] in
theorem section_through (u : V) (a : DomainAt S.domains u) :
    ∃ g : ∀ v, DomainAt T.domains v → DomainAt S.domains v,
      (∀ v b, F.map v (g v b) = b) ∧ g u (F.map u a) = a := by
  classical
  choose g e using F.onto
  let h (v : V) : DomainAt T.domains v → DomainAt S.domains v := fun b =>
    if eqn : v = u then
      if b = F.map v (eqn.symm ▸ a) then eqn.symm ▸ a else g v b
    else g v b
  refine ⟨h,fun v b => ?_,?_⟩
  · by_cases eqn : v = u
    · subst v
      by_cases same : b = F.map u a
      · subst b; simp [h]
      · simpa [h,same] using e u b
    · simpa [h,eqn] using e v b
  · simp [h]

noncomputable def table (q : Table V A) : Table V A :=
  q.onScope {x : q.Local S.domains | (fun i => (F.map _ (x i)).val) ∈ q.rows}

theorem mem_table (q : Table V A) (x : q.Local S.domains) :
    (fun i => (x i).val) ∈ (F.table q).rows ↔ (fun i => (F.map _ (x i)).val) ∈ q.rows :=
  q.mem_onScope _ x

theorem compatible (q : Table V A) (cl : q.CompatibleOn T.domains T.op) :
    (F.table q).CompatibleOn S.domains S.op := by
  apply Table.compatible_onScope
  intro _ x hx
  have e := funext fun i : Fin q.arity => congrArg Subtype.val (F.hom (q.scope i) () (fun k => x k i))
  exact (congrArg (· ∈ q.rows) e).mpr (cl (fun k i => F.map _ (x k i)) hx)

theorem subdirect {U : J → Table V A} (sd : SolutionsSubdirect U T.domains) :
    SolutionsSubdirect (fun j => F.table (U j)) S.domains := by
  intro u b hb
  let a : DomainAt S.domains u := ⟨b,hb⟩
  obtain ⟨g,right,pin⟩ := F.section_through u a
  obtain ⟨s,hs,e⟩ := sd u _ (F.map u a).property
  let z := fromTuple s hs.1
  let x (v) := g v (z v)
  refine ⟨fun v => (x v).val,⟨fun v => (x v).property,fun j => (F.mem_table _ (fun i => x ((U j).scope i))).mpr ?_⟩,?_⟩
  · simpa only [x,right,z,fromTuple,Table.Satisfied,Function.comp_def] using hs.2 j
  · exact congrArg Subtype.val ((congrArg (g u) (show z u = F.map u a from Subtype.ext e)).trans pin)

end DomainSurjections
end ZhukCSP.StrategyStage
