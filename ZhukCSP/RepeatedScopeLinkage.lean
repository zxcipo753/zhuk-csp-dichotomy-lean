import ZhukCSP.CoherentListWeakenings

namespace ZhukCSP

variable {V J A : Type} [Fintype A] {D : Domains V A} {N : J → Table V A}

/-- Repeated ports contribute equal values. If every distinct name is
essential, each original walk lifts to a walk on the projected tables. -/
theorem linked_core_of_essential_names (h : InstanceLinked N D)
    (essential : ∀ r i, ((N r).uniqueTable D).essentialColumn D i) :
    InstanceLinked (fun r => (N r).coreTable D) D := by
  let K (r : J) := (N r).uniqueTable D
  let L (r : J) := (N r).coreTable D
  let port (r : J) (j : Fin (N r).arity) : Fin (L r).arity :=
    ((K r).essentialEnumeration D).symm ⟨(N r).nameIndex j,essential _ _⟩
  have pos (r j) : (((K r).essentialEnumeration D) (port r j)).val=(N r).nameIndex j :=
    congrArg Subtype.val (((K r).essentialEnumeration D).apply_symm_apply _)
  have name (r j) : (L r).scope (port r j)=(N r).scope j :=
    (congrArg (K r).scope (pos r j)).trans ((N r).index_name j)
  have lift {u v} (p : Walk N u v) : ∀ {a b}, p.Connects D a b → ConnectedValues L D (u,a) (v,b) := by
    induction p with
    | nil => exact fun hit => ⟨.nil _,hit⟩
    | step r i j p ih =>
      rintro a b ⟨t,valid,prev,rfl⟩
      let d (j : Fin (L r).arity) := (N r).namePort (((K r).essentialEnumeration D) j).val
      have name' k : (L r).scope k = (N r).scope (d k) := ((N r).name_at _).symm
      have vk : (K r).Valid D (t ∘ (N r).namePort) :=
        (Table.valid_projectOn _ _ _ _ (fun j => ((N r).name_at j).symm) _).mpr ⟨t,valid,rfl⟩
      have vl : (L r).Valid D (t ∘ d) :=
        (Table.valid_projectOn _ _ _ _ (fun _ => rfl) _).mpr ⟨_,vk,rfl⟩
      have eqn k : t (d (port r k)) = t k := valid.2.2 _ _ ((name' _).symm.trans (name _ _))
      obtain ⟨q,hit⟩ := ih prev
      let e := q.reindex rfl (name _ _).symm
      let f := Walk.step (net := L) r (port r i) (port r j) e
      apply Exists.intro (f.reindex rfl (name _ _))
      apply (Walk.connects_reindex ..).mpr
      exact ⟨t ∘ d,vl,(congrArg (e.Connects D a) (eqn i)).mpr ((Walk.connects_reindex ..).mpr hit),eqn j⟩
  rintro v ⟨r,i,ev⟩ a b ha hb
  let j := (N r).namePort (((K r).essentialEnumeration D i).val)
  have occurs : Occurs N v := ⟨r,j,((N r).name_at _).trans ev⟩
  obtain ⟨p,hit⟩ := h v occurs a b ha hb
  exact lift p hit

end ZhukCSP
