import ZhukCSP.CrucialCoverAlternative

namespace ZhukCSP.Simplified

variable {V A J K : Type} {D : Domains V A} {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) (m+2)}

theorem push_row_walk (M : K → Table V A) (f : J → K) {u v} (p : Walk (M ∘ f) u v) :
    ∃ q : Walk M u v, ∀ a b, p.Connects D a b → q.Connects D a b := by
  induction p with
  | nil => exact ⟨.nil _,fun _ _ h => h⟩
  | step r i j p ih =>
    obtain ⟨q,keep⟩ := ih
    exact ⟨q.step (f r) i j,fun a b ⟨t,h,prev,eqn⟩ => ⟨t,h,keep _ _ prev,eqn⟩⟩

/-- Incidence connectivity, linkedness and a missing value survive a
bijective renumbering of the component's literal rows. -/
theorem reindex_marked_component (e : K ≃ J) (H : RectangularIncidences net D w)
    (conn : ConnectedIncidences H) (link : InstanceLinked net D) (miss : ¬ SolutionsSubdirect net D) :
    ∃ T : RectangularIncidences (net ∘ e) D w, ConnectedIncidences T ∧ InstanceLinked (net ∘ e) D ∧
      ¬ SolutionsSubdirect (net ∘ e) D := by
  let T : RectangularIncidences (net ∘ e) D w :=
    ⟨fun k => H.con (e k),fun k => H.shared (e k),fun k => H.rect (e k)⟩
  refine ⟨T,⟨fun k => conn.1 (e k),?_⟩,?_,?_⟩
  · intro a b
    have hg : ∀ {i j}, RowAdjacent H i j → RowAdjacent T (e.symm i) (e.symm j) := by
      rintro i j ⟨v,hi,hj,adj⟩
      exact ⟨v,by simpa only [Function.comp_apply,e.apply_symm_apply] using hi,
        by simpa only [Function.comp_apply,e.apply_symm_apply] using hj,
        by simpa only [T,e.apply_symm_apply] using adj⟩
    have path := Relation.ReflTransGen.lift e.symm (fun _ _ h => hg h) _ _ (conn.2 (e a) (e b))
    change Relation.ReflTransGen (RowAdjacent T) (e.symm (e a)) (e.symm (e b)) at path
    change Relation.ReflTransGen (RowAdjacent T) a b
    simpa only [e.symm_apply_apply] using path
  · rintro v ⟨k,i,name⟩ a b ha hb
    obtain ⟨p,h⟩ := link v ⟨e k,i,name⟩ a b ha hb
    have same : (net ∘ e) ∘ e.symm = net := funext (fun j => congrArg net (e.apply_symm_apply j))
    have pre : ConnectedValues ((net ∘ e) ∘ e.symm) D (v,a) (v,b) := same.symm ▸ (show ConnectedValues net D (v,a) (v,b) from ⟨p,h⟩)
    obtain ⟨p',hp⟩ := pre; obtain ⟨q,keep⟩ := push_row_walk (net ∘ e) e.symm p'
    exact ⟨q,keep a b hp⟩
  · intro sd; apply miss
    intro v a h; obtain ⟨s,sol,e'⟩ := sd v a h
    refine ⟨s,⟨sol.1,fun j => ?_⟩,e'⟩
    simpa only [Function.comp_apply,e.apply_symm_apply] using sol.2 (e.symm j)

end ZhukCSP.Simplified
