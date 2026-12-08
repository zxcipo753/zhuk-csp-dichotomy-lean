import ZhukCSP.WeakenedCoverOrigins

namespace ZhukCSP.ExpandedCover

variable {V W J K A : Type} {S : StrategyStage V A m} {net : J → Table V A}
    {child : K → Table W A} {E : Domains W A} {F : ExpandedCover net S.domains child E} {k : K}
    (o : F.Origin k)

def Origin.columnEquiv (j : Fin (child k).arity) :
    DomainAt E ((child k).scope j) ≃ DomainAt S.domains ((net o.index).scope (o.columns j)) where
  toFun a := ⟨a.val,(congrArg (fun v => (v,a.val) ∈ S.domains) (o.scope j)).mp ((F.domain _ _).mp a.property)⟩
  invFun a := ⟨a.val,(F.domain _ _).mpr ((congrArg (fun v => (v,a.val) ∈ S.domains) (o.scope j)).mpr a.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Origin.columnHom (j : Fin (child k).arity) :
    AlgHom (singleAlg (F.stage.op ((child k).scope j))) (singleAlg (S.op ((net o.index).scope (o.columns j)))) (o.columnEquiv j) := by
  intro s a; apply Subtype.ext
  exact SupportTree.OpValue.agree (w := S.op) (x := fun l => (a l).val) (y := fun l => (a l).val)
    ⟨(F.domainEquiv _) ∘ a,fun _ => rfl,rfl⟩ ⟨(o.columnEquiv j) ∘ a,fun _ => rfl,rfl⟩ (o.scope j) rfl

def Origin.tailProjection (inj : Function.Injective o.columns) (j : Fin (child k).arity)
    (t : (net o.index).Tail S.domains (o.columns j)) : (child k).Tail E j :=
  fun l => (o.columnEquiv l.val).symm (t ⟨o.columns l.val,fun e => l.property (inj e)⟩)

theorem Origin.tailProjection_onto [∀ v, Nonempty (DomainAt S.domains v)] (inj : Function.Injective o.columns)
    (j : Fin (child k).arity) : Function.Surjective (o.tailProjection inj j) := by
  classical
  intro t
  let f (l : {s // s ≠ j}) : {s // s ≠ o.columns j} := ⟨o.columns l.val,fun e => l.property (inj e)⟩
  let val (l : {s // s ≠ j}) := o.columnEquiv l.val (t l)
  let g (v : {s // s ≠ o.columns j}) : DomainAt S.domains ((net o.index).scope v.val) :=
    if h : ∃ l, f l = v then h.choose_spec ▸ val h.choose else Classical.choice inferInstance
  refine ⟨g,?_⟩; funext l; apply Subtype.ext
  have h : ∃ a, f a = f l := ⟨l,rfl⟩
  have same : h.choose = l := Subtype.ext (inj (congrArg Subtype.val h.choose_spec))
  have castval (v d : {s // s ≠ o.columns j}) (e : v=d) (x : DomainAt S.domains ((net o.index).scope v.val)) :
      (e ▸ x : DomainAt S.domains ((net o.index).scope d.val)).val = x.val := by subst d; rfl
  change (g (f l)).val = (t l).val
  rw [show g (f l) = _ from dite_eq_left h,castval]
  exact congrArg (fun a => (t a).val) same

/-- A retained cylinder and its child agree on the actual split relations,
including every domain value at a deleted tail coordinate. -/
theorem Origin.split_iff (inj : Function.Injective o.columns)
    (same : o.pulledRows = (net o.index).typedRows S.domains) (j : Fin (child k).arity)
    (a : DomainAt E ((child k).scope j)) (t : (net o.index).Tail S.domains (o.columns j)) :
    (net o.index).splitRow S.domains (o.columns j) (o.columnEquiv j a) t ↔
      (child k).splitRow E j a (o.tailProjection inj j t) := by
  let z := (net o.index).fill (o.columns j) (o.columnEquiv j a) t
  have e : (fun l => (z (o.columns l)).val) = fun l => ((child k).fill j a (o.tailProjection inj j t) l).val := by
    funext l; by_cases h : l=j
    · subst l; simp [z,Table.fill,Origin.columnEquiv]
    · have ne : o.columns l ≠ o.columns j := fun e => h (inj e)
      simp [z,Table.fill,h,ne,Origin.tailProjection,Origin.columnEquiv]
  exact ((Set.ext_iff.mp same z).symm).trans (congrArg (· ∈ (child k).rows) e).to_iff

end ZhukCSP.ExpandedCover
