import ZhukCSP.SurvivingClassFamily
import ZhukCSP.RelativeDividingCopies

namespace ZhukCSP.Simplified.DividingClassProblem

variable {V J A : Type} [Fintype V] [Fintype J] [Fintype A] {S : StrategyStage V A m}
    [∀ v, Nonempty (DomainAt S.domains v)] {N : J → Table V A} (P : DividingClassProblem N S)
    (F : CompatibleCover N S)

def pinned (q : P.Q) (x : DomainAssignment F.domains) (v : F.Vars) :=
  F.map.parent v = P.z → P.key (x v).val = q

def inParent (x : DomainAssignment F.domains) := ∀ v, F.map.domainEquiv v (x v) ∈ (P.B (F.map.parent v)).elts

/-- The first loss along an ordering of the anchor children. Every row
is tested against the same intermediate box and the same last occurrence. -/
structure LastPin (q : P.Q) where
  atVar : F.Vars
  name : F.map.parent atVar = P.z
  parentBox : ∀ v, Subalg (domainAlg F.map.stage.special v)
  root : ∀ v, Strong (parentBox v) (@Subalg.full _ _ (by
    have h := P.ambient (F.map.parent v); obtain ⟨a,ha⟩ := h; exact ⟨⟨a,(F.map.domain v a).mpr ha⟩⟩))
  child : Subalg (domainAlg F.map.stage.special atVar)
  edge : StepAt (.factor P.kind) (P.sigma.pull (F.valueAt_hom atVar name)) child (parentBox atVar)
  start : ∃ x ∈ tableSolutions F.child F.domains, ∀ v, x v ∈ (parentBox v).elts
  miss : ¬ ∃ x ∈ tableSolutions F.child F.domains, (∀ v, x v ∈ (parentBox v).elts) ∧ x atVar ∈ child.elts
  allPins : ∀ x, P.inParent F x → (∀ v, P.pinned F q x v) →
    (∀ v, x v ∈ (parentBox v).elts) ∧ x atVar ∈ child.elts

/-- The new pin lies in any specified set of children whose simultaneous
restriction first destroys feasibility. Pins outside the set can be fixed
before selecting the minimal killing subset. -/
theorem last_occurrence (q : P.Q) (a : DomainAt S.domains P.z) (ba : a ∈ (P.B P.z).elts)
    (aq : P.key a.val = q) (active : Set F.Vars)
    (start : ∃ x ∈ tableSolutions F.child F.domains, P.inParent F x ∧ ∀ v ∉ active, P.pinned F q x v)
    (absent : ¬ ∃ x ∈ tableSolutions F.child F.domains, P.inParent F x ∧ ∀ v, P.pinned F q x v) :
    ∃ L : P.LastPin F q, L.atVar ∈ active := by
  classical
  let _ := F.finiteVars
  let _ := Fintype.ofFinite F.Vars
  let hom (v) := F.valueAt_hom v rfl
  let B v := (P.B (F.map.parent v)).preimage (hom v) (F.map.domainEquiv v).surjective
  have br v := strong_pull (hom v) (F.map.domainEquiv v).surjective (P.root _)
  obtain ⟨C,step,cls⟩ := parallel_factor_block P.divides ⟨a,ba⟩
  let U v := if e : F.map.parent v=P.z then C.preimage (F.valueAt_hom v e) (F.valueAt v e).surjective else B v
  have eqB v {z} (e : F.map.parent v=z) : B v = (P.B z).preimage (F.valueAt_hom v e) (F.valueAt v e).surjective := by subst z; rfl
  have mem v (b : DomainAt F.domains v) : b ∈ (U v).elts ↔ b ∈ (B v).elts ∧
      (F.map.parent v=P.z → P.key b.val=q) := by
    by_cases e : F.map.parent v=P.z
    · rw [show U v = _ from dite_eq_left e,eqB v e]
      change F.valueAt v e b ∈ C.elts ↔ F.valueAt v e b ∈ (P.B P.z).elts ∧ _
      rw [cls,anchorCode_eq,F.valueAt_val,show anchorCode S P.z P.sigma a.val=q from aq]
      exact and_congr_right' ⟨fun h _ => h,fun h => h e⟩
    · rw [show U v = B v from dite_eq_right e]; simp [e]
  let fails (M : Finset F.Vars) := ¬ ∃ x ∈ tableSolutions F.child F.domains, P.inParent F x ∧
    ∀ v, (v ∉ active ∨ v ∈ M) → P.pinned F q x v
  have top : fails Finset.univ := fun ⟨x,sx,bx,h⟩ => absent ⟨x,sx,bx,fun v => h v (.inr (Finset.mem_univ _))⟩
  obtain ⟨M,_,minimal⟩ := Finite.exists_le_minimal top
  obtain ⟨v,hv⟩ : M.Nonempty := by
    by_contra! no
    obtain ⟨x,sx,bx,atx⟩ := start
    exact minimal.1 ⟨x,sx,bx,fun j h => atx j (h.resolve_right (by simp [no]))⟩
  obtain ⟨x,sx,bx,atx⟩ := Classical.not_not.mp (show ¬ fails (M.erase v) from
    fun h => Finset.notMem_erase v M (minimal.2 h (Finset.erase_subset ..) hv))
  have kill (y) (sy : y ∈ tableSolutions F.child F.domains) (by' : P.inParent F y)
      (hy : ∀ j, (j ∉ active ∨ j ∈ M.erase v) → P.pinned F q y j) (here : P.pinned F q y v) : False :=
    minimal.1 ⟨y,sy,by',fun j h => if e : j=v then e.symm ▸ here else hy j (h.imp_right (fun hj => Finset.mem_erase.mpr ⟨e,hj⟩))⟩
  have act : v ∈ active := Classical.byContradiction (fun h => kill x sx bx atx (atx v (.inl h)))
  have name : F.map.parent v=P.z := Classical.byContradiction (fun h => kill x sx bx atx (fun e => (h e).elim))
  let T j := if j ∉ active ∨ j ∈ M.erase v then U j else B j
  have tv : T v = B v := ite_eq_right (not_or.mpr ⟨not_not_intro act,Finset.notMem_erase v M⟩)
  have ut j (e : F.map.parent j=P.z) : StepAt (.factor P.kind) (P.sigma.pull (F.valueAt_hom j e)) (U j) (B j) := by
    rw [show U j = _ from dite_eq_left e,eqB j e]; exact stepAt_pull _ (F.valueAt j e).surjective step
  have contains (y : DomainAssignment F.domains) : (∀ j, y j ∈ (T j).elts) ↔ P.inParent F y ∧
      ∀ j, (j ∉ active ∨ j ∈ M.erase v) → P.pinned F q y j := by
    constructor
    · intro h; exact ⟨fun j => by by_cases p : j ∉ active ∨ j ∈ M.erase v
                                  · exact ((mem j _).mp ((show T j = U j from ite_eq_left p) ▸ h j)).1
                                  · exact (show y j ∈ (B j).elts from (show T j = B j from ite_eq_right p) ▸ h j),
        fun j p => ((mem j _).mp ((show T j = U j from ite_eq_left p) ▸ h j)).2⟩
    · rintro ⟨orig,pins⟩ j; by_cases p : j ∉ active ∨ j ∈ M.erase v
      · exact (show T j = U j from ite_eq_left p).symm ▸ (mem j _).mpr ⟨orig j,pins j p⟩
      · exact (show T j = B j from ite_eq_right p).symm ▸ orig j
  refine ⟨⟨v,name,T,?_,U v,tv.symm ▸ ut v name,⟨x,sx,(contains x).mpr ⟨bx,atx⟩⟩,
    fun ⟨y,sy,hy,uv⟩ => kill y sy ((contains y).mp hy).1 ((contains y).mp hy).2 ((mem v _).mp uv).2,
    fun y by' uy => ⟨(contains y).mpr ⟨by',fun j _ => uy j⟩,(mem v _).mpr ⟨by' v,uy v⟩⟩⟩,act⟩
  intro j
  by_cases p : j ∉ active ∨ j ∈ M.erase v
  · rw [show T j = U j from ite_eq_left p]; by_cases e : F.map.parent j=P.z
    · exact .cons ⟨_,ut j e⟩ (br j)
    · exact (show U j = B j from dite_eq_right e).symm ▸ br j
  · exact (show T j = B j from ite_eq_right p).symm ▸ br j

end ZhukCSP.Simplified.DividingClassProblem
