import ZhukCSP.CanonicalCrucialIncidences
import ZhukCSP.RelativeDividingCopies
import ZhukCSP.RenamedBridgeRoutes

namespace ZhukCSP.Simplified

theorem hom_of_inverse_equiv {P : Alg L X} {M : Alg L A} (e : X ≃ A) (hom : AlgHom P M e) :
    AlgHom M P e.symm := by
  intro s x; apply e.injective
  rw [e.apply_symm_apply,hom]
  exact congrArg (M.op s) (funext fun k => (e.apply_symm_apply (x k)).symm)

variable {V J A : Type} [Fintype A] {S : StrategyStage V A m} [∀ v, Nonempty (DomainAt S.domains v)]
    {net : J → Table V A} (F : CompatibleCover net S) {k : F.Rows} (o : F.map.Origin k)
    (inj : Function.Injective o.columns) (same : o.pulledRows = (net o.index).typedRows S.domains)
    (H : RectangularIncidences net S.domains S.op) (i : Fin (F.child k).arity)
    (sd : SolutionsSubdirect F.child F.domains)

/-- Both linearity and irreducibility transfer along the actual column of
a retained row. The other columns may occur in a different order. -/
theorem retained_incidence_type :
    let θ := rectangularCongruence ((F.child k).compatible_splitRow i (F.closed k)) (splitRow_left_total (one_of_solution_subdirect sd) k i)
      (o.copy_rectangle inj same i (H.rect o.index (o.columns i)))
    let σ := H.con o.index ((net o.index).scope (o.columns i))
    (IrreducibleCongruence σ ↔ IrreducibleCongruence θ) ∧
      (LinearEquality (factorOfCongruence (domainAlg F.map.stage.special _) θ).target ↔
       LinearEquality (factorOfCongruence (domainAlg S.special _) σ).target) := by
  intro θ σ
  have rel a b : θ.r a b ↔ σ.r (o.columnEquiv i a) (o.columnEquiv i b) :=
    (o.retained_shared inj same i a b).trans (H.shared o.index (o.columns i) _ _).symm
  have eqn : θ = σ.pull (o.columnHom i) := congruence_ext_rel rel
  have hom : (domainAlg F.map.stage.special ((F.child k).scope i)).Hom
      (domainAlg S.special ((net o.index).scope (o.columns i))) (o.columnEquiv i) := o.columnHom i
  let T := (factorOfCongruence (domainAlg S.special _) σ).precomp hom (o.columnEquiv i).surjective
  exact ⟨eqn.symm ▸ (irreducible_pull_iff (o.columnHom i) (o.columnEquiv i).surjective σ).symm,
    (factorOfCongruence (domainAlg F.map.stage.special _) θ).linear_iff_of_kernel T (fun a b =>
      (factor_kernel_iff θ a b).trans ((rel a b).trans
        (factor_kernel_iff (X := domainAlg S.special ((net o.index).scope (o.columns i))) σ (o.columnEquiv i a) (o.columnEquiv i b)).symm))⟩

/-- A whole path realized by the covering supplies the original route of
41. The source and target congruences belong to the parent variables. -/
theorem retained_cover_route {z v} (ez : F.map.parent v=z) {σ : Congruence (singleAlg (S.op z))}
    (path : ∃ p : Walk net (F.map.parent v) (F.map.parent ((F.child k).scope i)),
      ∀ a b, p.Connects S.domains a b → ∃ s, NetworkSolution F.child F.domains s ∧ s v=a ∧ s ((F.child k).scope i)=b) :
    let θ := rectangularCongruence ((F.child k).compatible_splitRow i (F.closed k)) (splitRow_left_total (one_of_solution_subdirect sd) k i)
      (o.copy_rectangle inj same i (H.rect o.index (o.columns i)))
    ∀ G : Bridge (σ.pull (F.valueAt_hom v ez)) θ, (∀ x ∈ tableSolutions F.child F.domains,
      G.rel (x v,x v) (x ((F.child k).scope i),x ((F.child k).scope i))) →
      BridgeRoute net (D := S.domains) (M := fun v => singleAlg (S.op v)) σ (H.con o.index ((net o.index).scope (o.columns i))) := by
  intro θ G diag
  let e := F.valueAt v ez
  let f := o.columnEquiv i
  have left a b : σ.r a b ↔ (σ.pull (F.valueAt_hom v ez)).r (e.symm a) (e.symm b) := by
    change _ ↔ σ.r (e (e.symm a)) (e (e.symm b)); rw [e.apply_symm_apply,e.apply_symm_apply]
  have right a b : (H.con o.index _).r a b ↔ θ.r (f.symm a) (f.symm b) := by
    apply (H.shared o.index (o.columns i) _ _).trans
    change _ ↔ Shared ((F.child k).splitRow F.domains i) (f.symm a) (f.symm b)
    simpa only [f,Equiv.apply_symm_apply] using (o.retained_shared inj same i (f.symm a) (f.symm b)).symm
  obtain ⟨R,diagonal⟩ := G.rename_equiv e.symm f.symm (hom_of_inverse_equiv e (F.valueAt_hom v ez))
    (hom_of_inverse_equiv f (o.columnHom i)) left right
  obtain ⟨p,walk⟩ := path
  refine ⟨p.reindex ez (o.scope i),R,fun a b h => ?_⟩
  obtain ⟨s,sol,atv,atx⟩ := walk _ _ ((p.connects_reindex ez (o.scope i) S.domains _ _).mp h)
  let y : DomainAssignment F.domains := fun x => ⟨s x,sol.1 x⟩
  have valA : (e.symm a).val = a.val :=
    (F.valueAt_val v ez (e.symm a)).symm.trans (congrArg Subtype.val (e.apply_symm_apply a))
  have l : y v = e.symm a := Subtype.ext (atv.trans valA.symm)
  have r : y ((F.child k).scope i) = f.symm b := Subtype.ext atx
  apply (diagonal a b).mpr; rw [← l,← r]; exact diag y sol.2

end ZhukCSP.Simplified
