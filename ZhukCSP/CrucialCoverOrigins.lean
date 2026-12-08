import ZhukCSP.Crucialization
import ZhukCSP.TreeAlgebra
import ZhukCSP.TaggedCoverRows

namespace ZhukCSP.ExpandedCover

variable {net : J → Table V A} {D E : Domains V A} {child : K → Table W A}
    {G B : Domains W A} {w : ∀ v, Op (DomainAt D v) m} {F : ExpandedCover net D child G}

/-- The cylinder on the *whole old scope* obtained by identifying parent
names in a new row. This operation can test whether T1 retained a constraint. -/
def Origin.pulledRows {k} (o : F.Origin k) : Set ((net o.index).Local D) :=
  {x | (fun i => (x (o.columns i)).val) ∈ (child k).rows}

theorem Origin.contains_rows {k} (o : F.Origin k) (inj : Function.Injective (net o.index).scope) :
    (net o.index).typedRows D ⊆ o.pulledRows := by
  intro z hz
  have valid : (net o.index).Valid D (fun j => (z j).val) :=
    ⟨hz,fun j => (z j).property,fun i j e => congrArg (fun i => (z i).val) (inj e)⟩
  exact (o.rows _ valid).1

theorem Origin.pulled_closed {k} (o : F.Origin k) (cl : ((child k).renameOn F.parent).CompatibleOn D w) :
    IsSubuniverse (singleAlg (piOp fun i => w ((net o.index).scope i))) o.pulledRows := by
  intro s x hx
  let y (l : Fin m) (i : Fin (child k).arity) : DomainAt D (F.parent ((child k).scope i)) :=
    ⟨(x l (o.columns i)).val,(congrArg (fun v => (v,(x l (o.columns i)).val) ∈ D) (o.scope i)).mpr
      (x l (o.columns i)).property⟩
  have h := cl y hx
  have e (i) : (w _ (fun l => y l i)).val = (w _ (fun l => x l (o.columns i))).val :=
    SupportTree.OpValue.agree (x := fun l => (y l i).val) (y := fun l => (x l (o.columns i)).val)
      ⟨fun l => y l i,fun _ => rfl,rfl⟩ ⟨fun l => x l (o.columns i),fun _ => rfl,rfl⟩ (o.scope i) rfl
  exact (congrArg (fun z => z ∈ (child k).rows) (funext e)).mp h

theorem Origin.pulled_satisfied {k} (o : F.Origin k) (x : DomainAssignment D) :
    (net o.index).view x ∈ o.pulledRows ↔ (child k).Satisfied (x.values ∘ F.parent) := by
  have e : (fun i => (x ((net o.index).scope (o.columns i))).val) = (x.values ∘ F.parent) ∘ (child k).scope :=
    funext (fun i => congrArg x.values (o.scope i).symm)
  unfold Origin.pulledRows Table.view Table.Satisfied
  exact congrArg (fun z => z ∈ (child k).rows) e |>.to_iff

/-- The relation-retention assertion of 8.24. If the child is still empty
in the inherited box, every crucial old row occurs exactly as a pulled-back
child relation. Every strict weakening accepts its crucial witness. -/
theorem retains_crucial_rows (F : ExpandedCover net D child G) (crucial : CrucialIn net D E w)
    (inj : ∀ r, Function.Injective (net r).scope)
    (compat : ∀ k, ((child k).renameOn F.parent).CompatibleOn D w)
    (domains : ∀ v a, (v,a) ∈ B ↔ (F.parent v,a) ∈ E) (bad : ¬ ∃ y, NetworkSolution child B y) (r : J) :
    ∃ (k : K) (o : F.Origin k), o.index = r ∧ o.pulledRows = (net o.index).typedRows D := by
  classical
  by_contra nope
  obtain ⟨x,hx,rest,_,all⟩ := crucial.2 r
  refine bad ⟨x.values ∘ F.parent,fun v => (domains v _).mpr (hx _),fun k => ?_⟩
  by_cases has : Nonempty (F.Origin k)
  · obtain ⟨o⟩ := has
    apply (o.pulled_satisfied x).mp
    have le := o.contains_rows (inj o.index)
    by_cases e : o.index = r
    · subst r
      exact all o.pulledRows (o.pulled_closed (compat k)) (lt_of_le_of_ne le (fun h => nope ⟨k,o,rfl,h.symm⟩))
    · exact le (rest o.index e)
  · obtain ⟨v,hv,diag⟩ := F.diagonal_of_no_origin k has
    have e : (x.values ∘ F.parent) ∘ (child k).scope = fun _ => x.values v :=
      funext (fun i => congrArg x.values (hv i))
    change _ ∘ (child k).scope ∈ (child k).rows
    rw [e]; exact (diag _ (x v).property).1

/-- Every essential coordinate of a retained constraint has an actual
occurrence in the child. The criterion permits repeated selected columns. -/
theorem Origin.hits_essential {k} (o : F.Origin k) (same : o.pulledRows = (net o.index).typedRows D)
    (i : Fin (net o.index).arity) (ess : ∃ x ∈ (net o.index).typedRows D, ∃ y : (net o.index).Local D,
      y ∉ (net o.index).typedRows D ∧ ∀ j, j ≠ i → x j = y j) : ∃ j, o.columns j = i := by
  classical
  by_contra! miss
  obtain ⟨x,hx,y,hy,e⟩ := ess
  rw [← same] at hx hy
  have eqn : (fun j => (x (o.columns j)).val) = (fun j => (y (o.columns j)).val) :=
    funext (fun j => congrArg Subtype.val (e _ (miss j)))
  exact hy ((congrArg (fun z => z ∈ (child k).rows) eqn).mp hx)

end ZhukCSP.ExpandedCover
