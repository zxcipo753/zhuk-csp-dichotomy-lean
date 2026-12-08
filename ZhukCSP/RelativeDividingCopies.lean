import ZhukCSP.CommonClassOrigins
import ZhukCSP.MinimalDividingOccurrences
import ZhukCSP.CoveredPCClassBoxes

namespace ZhukCSP.Simplified.CompatibleCover

variable {V J A Q : Type} [Fintype A] {S : StrategyStage V A m} {net : J → Table V A}
    (F : CompatibleCover net S)

def valueAt (v : F.Vars) {z : V} (e : F.map.parent v = z) : DomainAt F.domains v ≃ DomainAt S.domains z := by
  subst z; exact F.map.domainEquiv v

theorem valueAt_val (v : F.Vars) {z : V} (e : F.map.parent v = z) (a : DomainAt F.domains v) :
    (F.valueAt v e a).val = a.val := by subst z; rfl

theorem valueAt_hom (v : F.Vars) {z : V} (e : F.map.parent v = z) :
    (domainAlg F.map.stage.special v).Hom (domainAlg S.special z) (F.valueAt v e) := by subst z; intro _ _; rfl

/-- Choose a congruence class at a weakened row of a common-class
obstruction, then choose a last occurrence from a minimal killing set.
Its bridge tracks the solutions on the whole unrestricted cover. -/
theorem relative_class_incidence [∀ v, Nonempty (DomainAt S.domains v)]
    (B : ∀ v, Subalg (domainAlg S.special v)) (root : ∀ v, Strong (B v) (Subalg.full _))
    (z : V) {t : DividingType} {σ : Congruence (singleAlg (S.op z))} {C : Subalg (domainAlg S.special z)}
    (step : StepAt (.factor t) σ C (B z)) (key : A → Q)
    (code : ∀ a b : DomainAt S.domains z, σ.r a b ↔ key a.val=key b.val)
    (k : F.Rows) (i : Fin (F.child k).arity)
    (sd : SolutionsSubdirect F.child F.domains) (rect : RectangularAt ((F.child k).splitRow F.domains i))
    (old : ∃ x ∈ tableSolutions F.child F.domains, ∀ v, F.map.domainEquiv v (x v) ∈ (B (F.map.parent v)).elts)
    (bad : CrucialRows F.child F.domains F.map.stage.op (commonClassBox F (boxDomains S.domains (fun v => (B v).elts)) z key)) :
    let θ := rectangularCongruence ((F.child k).compatible_splitRow i (F.closed k)) (splitRow_left_total (one_of_solution_subdirect sd) k i) rect
    IrreducibleCongruence θ → t.matches (factorOfCongruence (domainAlg F.map.stage.special _) θ).target ∧
      ∃ (v : F.Vars) (e : F.map.parent v=z) (H : Bridge (σ.pull (F.valueAt_hom v e)) θ), ∀ x ∈ tableSolutions F.child F.domains,
        H.rel (x v,x v) (x ((F.child k).scope i),x ((F.child k).scope i)) := by
  classical
  intro θ irr
  obtain ⟨a,sa,ba⟩ := old
  obtain ⟨b,⟨bb,q,chosen⟩,other,weak⟩ := bad.2 k
  let _ := F.finiteVars; let _ := Fintype.ofFinite F.Vars
  let _ (v : F.Vars) : Nonempty (DomainAt F.map.stage.domains v) := ⟨a v⟩
  have has : ∃ v, F.map.parent v=z := by
    by_contra! no
    exact bad.1 ⟨a,⟨fun v => (mem_boxDomains (F.map.domainEquiv v (a v))).mpr (ba v),q,fun v e => (no v e).elim⟩,sa⟩
  obtain ⟨j,ej⟩ := has
  let rep := F.valueAt j ej (b j)
  have repB : rep ∈ (B z).elts := (mem_boxDomains rep).mp (by rw [F.valueAt_val]; exact ej ▸ bb j)
  obtain ⟨G,gs,pin⟩ := parallel_factor_block step ⟨rep,repB⟩
  let hom (v) := F.valueAt_hom v rfl
  let P v := (B (F.map.parent v)).preimage (hom v) (F.map.domainEquiv v).surjective
  let U v := if e : F.map.parent v=z then G.preimage (F.valueAt_hom v e) (F.valueAt v e).surjective else P v
  let tag (v) := if e : F.map.parent v=z then σ.pull (F.valueAt_hom v e) else equalityCongruence (singleAlg (F.map.stage.op v))
  have atZ (v) (e : F.map.parent v=z) : P v = (B z).preimage (F.valueAt_hom v e) (F.valueAt v e).surjective := by cases e; rfl
  have edges (v) : U v=P v ∨ StepAt (.factor t) (tag v) (U v) (P v) := by
    by_cases e : F.map.parent v=z
    · right; rw [show tag v = _ from dite_eq_left e,show U v = _ from dite_eq_left e,atZ v e]
      exact stepAt_pull (F.valueAt_hom v e) (F.valueAt v e).surjective gs
    · exact Or.inl (dite_eq_right e)
  have cls v (x : DomainAt F.domains v) : x ∈ (U v).elts ↔ x ∈ (P v).elts ∧ (F.map.parent v=z → key x.val=q) := by
    by_cases e : F.map.parent v=z
    · rw [show U v = _ from dite_eq_left e,atZ v e]
      change F.valueAt v e x ∈ G.elts ↔ F.valueAt v e x ∈ (B z).elts ∧ _
      rw [pin,code,F.valueAt_val,F.valueAt_val,chosen j ej]
      exact and_congr_right (fun _ => ⟨fun h _ => h,fun h => h e⟩)
    · rw [show U v = P v from dite_eq_right e]; simp [e]
  have parent v : Strong (P v) (Subalg.full _) := strong_pull (hom v) (F.map.domainEquiv v).surjective (root _)
  obtain ⟨M,⟨v,vm⟩,_,each⟩ := minimal_dividing_occurrences F.map.stage.special F.closed sd k i rect P U parent t tag edges
    ⟨a,sa,ba⟩ (fun ⟨x,sx,ux⟩ => bad.1 ⟨x,⟨fun v => (mem_boxDomains (F.map.domainEquiv v (x v))).mpr ((cls v _).mp (ux v)).1,
      q,fun v => ((cls v _).mp (ux v)).2⟩,sx⟩)
    ⟨b,fun v => (cls v _).mpr ⟨(mem_boxDomains (F.map.domainEquiv v (b v))).mp (bb v),chosen v⟩,other,weak⟩ irr
  obtain ⟨_,st,ty,H,diag⟩ := each v vm
  have e : F.map.parent v=z := by
    by_contra no
    exact st.1.ne (congrArg Subalg.elts (show U v = P v from dite_eq_right no))
  have result : ∃ H : Bridge (tag v) θ, ∀ x ∈ tableSolutions F.child F.domains,
      H.rel (x v,x v) (x ((F.child k).scope i),x ((F.child k).scope i)) := ⟨H,diag⟩
  exact ⟨ty,v,e,(show tag v = _ from dite_eq_left e) ▸ result⟩

end ZhukCSP.Simplified.CompatibleCover
