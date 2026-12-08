import ZhukCSP.EmbeddedIncidences
import ZhukCSP.CrucialMarkedCover

namespace ZhukCSP.Simplified.VariableCopy

variable {V W A J : Type} {D : Domains V A} {E : Domains W A}
    {w : ∀ v, Op (DomainAt D v) (m+2)} {w' : ∀ v, Op (DomainAt E v) (m+2)}
    (u : VariableCopy D E w w') {N : J → Table V A}

theorem copy_walk {a b} (p : Walk N a b) :
    ∃ q : Walk (fun r => (N r).renameOn u.var) (u.var a) (u.var b),
      ∀ x y, p.Connects D x y → q.Connects E x y := by
  induction p with
  | nil => exact ⟨.nil _,fun _ _ h => ⟨h.1,(u.dom _ _).mpr h.2⟩⟩
  | step r i j _ ih =>
    obtain ⟨q,inc⟩ := ih
    exact ⟨Walk.step (net := fun k => (N k).renameOn u.var) r i j q,fun _ _ ⟨t,valid,start,last⟩ =>
      ⟨t,⟨valid.1,fun k => (u.dom _ _).mpr (valid.2.1 k),
        fun k l same => valid.2.2 k l (u.var.injective same)⟩,inc _ _ start,last⟩⟩

theorem linked (lk : InstanceLinked N D) : InstanceLinked (fun r => (N r).renameOn u.var) E := by
  rintro _ ⟨r,i,rfl⟩ a b ha hb
  obtain ⟨p,h⟩ := lk _ ⟨r,i,rfl⟩ a b ((u.dom _ _).mp ha) ((u.dom _ _).mp hb)
  obtain ⟨q,inc⟩ := u.copy_walk p
  exact ⟨q,inc _ _ h⟩

theorem missing (miss : ¬ SolutionsSubdirect N D) : ¬ SolutionsSubdirect (fun r => (N r).renameOn u.var) E := by
  intro sd; apply miss
  intro v a ha
  obtain ⟨s,sol,e⟩ := sd _ a ((u.dom v a).mpr ha)
  exact ⟨s ∘ u.var,⟨fun j => (u.dom j _).mp (sol.1 _),sol.2⟩,e⟩

/-- Transport the linked non-subdirect part of a cover into a larger
variable set and a larger family of rows, retaining both literal embeddings. -/
theorem mark_range {K : Type} {M : K → Table W A} (f : J ↪ K)
    (row : ∀ j, M (f j) = (N j).renameOn u.var) (di : ∀ j, Function.Injective (N j).scope)
    (H : RectangularIncidences N D w) (conn : ConnectedIncidences H)
    (lk : InstanceLinked N D) (miss : ¬ SolutionsSubdirect N D) :
    (∀ k ∈ Set.range f, Function.Injective (M k).scope) ∧
      ∃ R : RectangularIncidences (fun r : Set.range f => M r.val) E w', ConnectedIncidences R ∧
        InstanceLinked (fun r : Set.range f => M r.val) E ∧ ¬ SolutionsSubdirect (fun r : Set.range f => M r.val) E := by
  let e := (Equiv.ofInjective f f.injective).symm
  refine ⟨fun k ⟨j,ej⟩ => ej ▸ (row j).symm ▸ u.var.injective.comp (di j),?_⟩
  let L (j : J) := (N j).renameOn u.var
  have eqn : (fun r : Set.range f => M r.val) = L ∘ e := funext (fun r => by
    have iden : f (e r) = r.val := congrArg Subtype.val (e.symm_apply_apply r)
    exact iden ▸ row (e r))
  rw [eqn]
  exact reindex_marked_component e (u.incidences H) (u.connected H conn) (u.linked lk) (u.missing miss)

end ZhukCSP.Simplified.VariableCopy
