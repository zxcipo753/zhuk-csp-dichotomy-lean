import ZhukCSP.MinimalShapeDrop
import ZhukCSP.CoverStrategyRestriction

namespace ZhukCSP.ExpandedCover

variable {J K V W A : Type} [Fintype A] {S : StrategyStage V A m}
    {net : J → Table V A} {child : K → Table W A} {D : Domains W A}
    (F : ExpandedCover net S.domains child D)

def domainEquiv (v : W) : DomainAt D v ≃ DomainAt S.domains (F.parent v) where
  toFun x := ⟨x.val,(F.domain v _).mp x.property⟩
  invFun x := ⟨x.val,(F.domain v _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def stage : StrategyStage W A m :=
  let op v x := (F.domainEquiv v).symm (S.op (F.parent v) ((F.domainEquiv v) ∘ x))
  ⟨D,op,fun v => special_wnu_of_injective (w := op v) (f := F.domainEquiv v) (fun _ _ => rfl)
    (F.domainEquiv v).injective (S.special _)⟩

omit [Fintype A] in
theorem stage_inducedBy {w} (h : S.InducedBy w) : F.stage.InducedBy w :=
  fun v x => h (F.parent v) ((F.domainEquiv v) ∘ x)

/-- Minimality at every coordinate pulls back along an expanded covering.
A child may omit a changed parent variable, so the lifted step can be an
identity. The ambient rank after a proper parent step still drops. -/
def minimalStep {E : Domains V A} (r : S.MinimalDomainStep E) :
    F.stage.MinimalDomainStep (F.restrictedDomains E) where
  kind := r.kind
  subset := by classical exact Finset.filter_subset ..
  binaryFree := fun h v B abs ne => by
    let e := F.domainEquiv v
    have incl : AlgHom (singleAlg (S.op (F.parent v))) (singleAlg (F.stage.op v)) e.symm := fun _ _ => rfl
    have onto : (e.symm ⁻¹' B).Nonempty := by obtain ⟨b,hb⟩ := ne; exact ⟨e b,hb⟩
    have full := r.binaryFree h (F.parent v) _ (preimage_absorbs incl abs) onto
    exact Set.eq_univ_iff_forall.mpr fun a => Set.eq_univ_iff_forall.mp full (e a)
  centerFree := fun h v B c ne => by
    let e := F.domainEquiv v
    have incl : AlgHom (singleAlg (S.op (F.parent v))) (singleAlg (F.stage.op v)) e.symm := fun _ _ => rfl
    have onto : (e.symm ⁻¹' B).Nonempty := by obtain ⟨b,hb⟩ := ne; exact ⟨e b,hb⟩
    have full := r.centerFree h (F.parent v) _ (central_preimage (S.special _) incl e.symm.surjective c) onto
    exact Set.eq_univ_iff_forall.mpr fun a => Set.eq_univ_iff_forall.mp full (e a)
  minimal v := by
    classical
    let e := F.domainEquiv v
    have f : AlgHom (singleAlg (F.stage.op v)) (singleAlg (S.op (F.parent v))) e := fun _ _ => rfl
    have g : AlgHom (singleAlg (S.op (F.parent v))) (singleAlg (F.stage.op v)) e.symm := fun _ _ => rfl
    have eqn : domainFiber D (F.restrictedDomains E) v = e ⁻¹' domainFiber S.domains E (F.parent v) :=
      Set.ext fun a => F.mem_restrictedDomains r.subset v a.val
    change Minimal (fun U => U.Nonempty ∧ StrategyStage.DomainBlock r.kind (F.stage.op v) U) (domainFiber D (F.restrictedDomains E) v)
    rw [eqn]
    have h := r.minimal (F.parent v)
    obtain ⟨a,ha⟩ := h.1.1
    refine ⟨⟨⟨e.symm a,ha⟩,StrategyStage.domainBlock_preimage_onto (F.stage.special v)
      (S.special _) f e.surjective h.1.2 h.1.1⟩,?_⟩
    rintro C ⟨⟨b,hb⟩,typed⟩ le
    have back := StrategyStage.domainBlock_preimage_onto (S.special _) (F.stage.special v)
      g e.symm.surjective typed ⟨b,hb⟩
    have sub : e.symm ⁻¹' C ⊆ domainFiber S.domains E (F.parent v) := fun x hx => le (a := e.symm x) hx
    have leBack : domainFiber S.domains E (F.parent v) ⊆ e.symm ⁻¹' C := h.2 ⟨⟨e b,hb⟩,back⟩ sub
    exact fun x hx => leBack (a := e x) hx

theorem restricted_rank_lt [Fintype V] [Fintype W] {E} (r : S.MinimalDomainStep E)
    (lt : E ⊂ S.domains) {w} (h : S.InducedBy w) :
    shapeRank (domainShapes (F.restrictedDomains E)) < shapeRank (domainShapes S.domains) :=
  (shapeRank_cover_le (F.onRestriction r.subset)).trans_lt (r.strict_rank lt h)

end ZhukCSP.ExpandedCover
