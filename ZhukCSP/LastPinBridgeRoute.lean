import ZhukCSP.LastClassOccurrence
import ZhukCSP.RetainedDividingRoutes

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V J A : Type} [Fintype V] [Fintype A] [Fintype J] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A} {P : DividingClassProblem N S}
    {F : CompatibleCover N S} {q : P.Q}

/-- Apply Lemma 39 at the last pin and transport the resulting bridge to
the original variables. A whole realized walk supplies the diagonal. -/
theorem LastPin.route (L : P.LastPin F q) (k : F.Rows) (i : Fin (F.child k).arity)
    {v : V} (name : F.map.parent ((F.child k).scope i) = v)
    (θ : Congruence (singleAlg (S.op v))) (irr : IrreducibleCongruence θ)
    (sd : SolutionsSubdirect F.child F.domains) (rect : RectangularAt ((F.child k).splitRow F.domains i))
    (shared : ∀ x y, Shared ((F.child k).splitRow F.domains i) x y ↔
      θ.r (F.valueAt _ name x) (F.valueAt _ name y))
    (weak : ∃ x : DomainAssignment F.domains, P.inParent F x ∧ (∀ j, P.pinned F q x j) ∧
      (∀ l, l ≠ k → (F.child l).Satisfied x.values) ∧ ((F.child k).cover F.map.stage.op).Satisfied x.values)
    (path : ∃ p : Walk N (F.map.parent L.atVar) (F.map.parent ((F.child k).scope i)),
      ∀ a b, p.Connects S.domains a b → ∃ s, NetworkSolution F.child F.domains s ∧
        s L.atVar=a ∧ s ((F.child k).scope i)=b) :
    (P.kind = .linear ↔ LinearEquality (factorOfCongruence (domainAlg S.special v) θ).target) ∧
      BridgeRoute N (D := S.domains) (M := fun v => singleAlg (S.op v)) P.sigma θ := by
  let _ := F.finiteVars
  let _ := Fintype.ofFinite F.Vars
  let _ (u : F.Vars) : Nonempty (DomainAt F.map.stage.domains u) := by
    obtain ⟨a,ha⟩ := P.ambient (F.map.parent u); exact ⟨⟨a,(F.map.domain _ _).mpr ha⟩⟩
  let e := F.valueAt L.atVar L.name
  let f := F.valueAt ((F.child k).scope i) name
  let τ := rectangularCongruence ((F.child k).compatible_splitRow i (F.closed k))
    (splitRow_left_total (one_of_solution_subdirect sd) k i) rect
  have eqn : τ = θ.pull (F.valueAt_hom _ name) := congruence_ext_rel shared
  have ir : IrreducibleCongruence τ := eqn.symm ▸ (irreducible_pull_iff _ f.surjective θ).mpr irr
  obtain ⟨x,bx,qx,others,cov⟩ := weak
  obtain ⟨lin,G,diag⟩ := (table_pin_incidence F.map.stage.special F.closed sd k i rect L.parentBox L.root L.atVar L.edge
    L.start L.miss ⟨x,(L.allPins x bx qx).1,(L.allPins x bx qx).2,others,cov⟩ ir).2 P.kind rfl
  let T := factorOfCongruence (domainAlg S.special v) θ
  let U := factorOfCongruence (domainAlg F.map.stage.special _) τ
  have types := U.linear_iff_of_kernel (T.precomp (F.valueAt_hom _ name) f.surjective) (fun a b =>
    (factor_kernel_iff τ a b).trans ((shared a b).trans ((factor_kernel_iff (X := domainAlg S.special v) θ _ _).symm)))
  have type : P.kind = .linear ↔ LinearEquality T.target := by
    rcases P.type_ok with h | h
    · exact ⟨fun _ => types.mp (show LinearEquality U.target from (h ▸ lin : DividingType.linear.matches U.target).2),fun _ => h⟩
    · have no := (show DividingType.pc.matches U.target from h ▸ lin).2
      exact ⟨fun e => False.elim ((by decide : DividingType.pc ≠ .linear) (h.symm.trans e)),
        fun y => (no (types.mpr y)).elim⟩
  have left a b : P.sigma.r a b ↔ (P.sigma.pull (F.valueAt_hom _ L.name)).r (e.symm a) (e.symm b) := by
    change _ ↔ P.sigma.r (e (e.symm a)) (e (e.symm b)); rw [e.apply_symm_apply,e.apply_symm_apply]
  have right a b : θ.r a b ↔ τ.r (f.symm a) (f.symm b) := by
    rw [eqn]
    change θ.r a b ↔ θ.r (f (f.symm a)) (f (f.symm b)); rw [f.apply_symm_apply,f.apply_symm_apply]
  obtain ⟨R,test⟩ := G.rename_equiv e.symm f.symm (hom_of_inverse_equiv e (F.valueAt_hom _ L.name))
    (hom_of_inverse_equiv f (F.valueAt_hom _ name)) left right
  obtain ⟨p,real⟩ := path
  refine ⟨type,p.reindex L.name name,R,fun a b h => ?_⟩
  obtain ⟨s,ss,ea,eb⟩ := real _ _ ((p.connects_reindex L.name name _ _ _).mp h)
  let y : DomainAssignment F.domains := fun v => ⟨s v,ss.1 v⟩
  have av : y L.atVar = e.symm a := e.injective (by apply Subtype.ext; simpa only [Equiv.apply_symm_apply,F.valueAt_val,e] using ea)
  have bv : y ((F.child k).scope i) = f.symm b := f.injective (by apply Subtype.ext; simpa only [Equiv.apply_symm_apply,F.valueAt_val,f] using eb)
  exact (test a b).mpr (av ▸ bv ▸ diag y ss.2)

end ZhukCSP.Simplified.DividingClassProblem
