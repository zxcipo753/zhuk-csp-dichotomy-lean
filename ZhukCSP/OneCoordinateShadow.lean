import ZhukCSP.ComponentIncidences

namespace ZhukCSP

/-- Enlarge a table along one incidence by a congruence that connects
an additional pair there. Every tuple of the least compatible cover then
has an original representative agreeing away from that one coordinate. -/
theorem RectangularIncidences.shadow_one_coordinate {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w)
    (r : J) (i : Fin (net r).arity) (cl : (net r).CompatibleOn D w)
    (onto : ∀ b : DomainAt D ((net r).scope i), ∃ z ∈ (net r).typedRows D, z i = b)
    {σ : Congruence (singleAlg (w ((net r).scope i)))}
    (extra : ∃ a b, σ.r a b ∧ ¬ (H.con r ((net r).scope i)).r a b)
    {x : (net r).Local D} (hx : x ∈ relationCover
      (singleAlg (piOp fun l => w ((net r).scope l))) ((net r).typedRows D)) :
    ∃ z ∈ (net r).typedRows D, σ.r (x i) (z i) ∧ ∀ j, j ≠ i → x j = z j := by
  classical
  let q := net r
  let Q : Set (q.Local D) := {x | ∃ z ∈ q.typedRows D, σ.r (x i) (z i) ∧ ∀ j, j ≠ i → x j = z j}
  have closed : IsSubuniverse (singleAlg (piOp fun l => w (q.scope l))) Q := by
    intro s y hy
    choose z hz eqn others using hy
    exact ⟨fun l => w _ (fun k => z k l),cl z hz,σ.compat () _ _ eqn,
      fun j ne => congrArg (w _) (funext fun k => others k j ne)⟩
  have sub : q.typedRows D ⊆ Q := fun y hy => ⟨y,hy,σ.refl _,fun _ _ => rfl⟩
  obtain ⟨a,b,e,miss⟩ := extra
  obtain ⟨z,hz,atI⟩ := onto b
  let y := Function.update z i a
  have yi : y i = a := Function.update_self ..
  have inside : y ∈ Q := ⟨z,hz,yi.symm ▸ atI.symm ▸ e,fun j ne => Function.update_of_ne ne ..⟩
  have out : y ∉ q.typedRows D := by
    intro hold
    apply miss
    apply (H.shared r i a b).mpr
    refine ⟨fun j => z j.val,?_,?_⟩
    · have h := (q.split_local i y).mpr hold
      have tails : (fun j : {k // k ≠ i} => y j.val) = (fun j : {k : Fin q.arity // k ≠ i} => z j.val) :=
        funext fun j => Function.update_of_ne j.property ..
      rwa [yi,tails] at h
    · have h := (q.split_local i z).mpr hz
      rwa [atI] at h
  exact hx Q closed (lt_of_le_of_ne sub fun eqn => out (eqn.symm ▸ inside))

/-- A section which selects connected values across each row also selects
connected values across every walk. The witnessing walk may change. -/
theorem connected_along_scope_walk {net : J → Table V A} {D : Domains V A} (x : DomainAssignment D)
    (rows : ∀ r i j, ConnectedValues net D ((net r).scope i,x.values ((net r).scope i))
      ((net r).scope j,x.values ((net r).scope j))) {u v} (p : Walk net u v) :
    ConnectedValues net D (u,x.values u) (v,x.values v) := by
  induction p with
  | nil => exact ⟨.nil _,rfl,(x _).property⟩
  | step r i j _ ih => exact connectedValues_trans ih (rows r i j)

end ZhukCSP
