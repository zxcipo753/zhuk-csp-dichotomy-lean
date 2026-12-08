import ZhukCSP.EssentialScopes
import ZhukCSP.ScopedCrucialSelection

namespace ZhukCSP.Table

variable {V A : Type} [Fintype A] (q : Table V A) {D : Domains V A}
    (inj : Function.Injective q.scope) (live : ∀ v, ∃ a, (v,a) ∈ D)

include inj live

theorem essential_view_onto : Function.Surjective (q.essentialView D) := by
  intro z
  obtain ⟨x,h⟩ := (q.essentialTable D).view_onto (q.essential_scope_injective D inj) live z
  exact ⟨q.view x,h⟩

theorem essential_closed {w : ∀ v, Op (DomainAt D v) n} (cl : q.CompatibleOn D w) :
    (q.essentialTable D).CompatibleOn D w := by
  intro y hy
  choose z eqn using fun i => q.essential_view_onto inj live (y i)
  have lift (i) := (q.essential_rows D inj (z i)).mp ((eqn i).symm ▸ hy i)
  have eqn' : q.essentialView D (piOp (fun i => w (q.scope i)) z) = piOp (fun i => w ((q.essentialTable D).scope i)) y :=
    funext fun i => congrArg (w _) (funext fun j => congrFun (eqn j) i)
  change piOp (fun i => w ((q.essentialTable D).scope i)) y ∈ (q.essentialTable D).typedRows D
  exact eqn' ▸ (q.essential_rows D inj _).mpr (cl z lift)

theorem essential_preserves_cover {w : ∀ v, Op (DomainAt D v) n} {x : q.Local D}
    (hx : x ∈ relationCover (singleAlg (piOp fun i => w (q.scope i))) (q.typedRows D)) :
    q.essentialView D x ∈ relationCover (singleAlg (piOp fun i => w ((q.essentialTable D).scope i)))
      ((q.essentialTable D).typedRows D) := by
  intro R cl lt
  let P := q.essentialView D ⁻¹' R
  have sub : q.typedRows D ⊆ P := fun y hy => lt.le ((q.essential_rows D inj y).mpr hy)
  obtain ⟨_,u,hu,out⟩ := Set.ssubset_iff_exists.mp lt
  obtain ⟨z,rfl⟩ := q.essential_view_onto inj live u
  exact hx P (fun s y h => cl s (q.essentialView D ∘ y) h)
    (lt_of_le_of_ne sub (fun e => out ((q.essential_rows D inj z).mpr (e.symm ▸ hu))))

end ZhukCSP.Table

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype A] {D : Domains V A} {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) n}

noncomputable def essential_network_cover (net : J → Table V A) (D : Domains V A) :
    ExpandedCover net D (fun r => (net r).essentialTable D) D where
  parent := id
  domain _ _ := Iff.rfl
  row r := .weak r (fun i => ((net r).essentialEnumeration D i).val) (fun _ => rfl) (fun _ _ h => h)
    (fun t h => (Table.valid_projectOn _ D _ _ (fun _ => rfl) _).mpr ⟨t,h,rfl⟩)

/-- Removing all dummy columns preserves cruciality in the very same
assignment box, including the all-weaker witness for every normalized row. -/
theorem crucial_essential_rows (inj : ∀ r, Function.Injective (net r).scope) (live : ∀ v, ∃ a, (v,a) ∈ D)
    {box : Set (DomainAssignment D)} (h : CrucialRows net D w box) :
    CrucialRows (fun r => (net r).essentialTable D) D w box := by
  have sat (r) (x : DomainAssignment D) := (net r).essential_rows D (inj r) ((net r).view x)
  refine ⟨fun ⟨x,bx,sx⟩ => h.1 ⟨x,bx,fun r => (sat r x).mp (sx r)⟩,fun r => ?_⟩
  obtain ⟨x,bx,other,weak⟩ := h.2 r
  refine ⟨x,bx,fun j ne => (sat j x).mpr (other j ne),?_⟩
  apply (((net r).essentialTable D).mem_onScope _ _).mpr
  exact (net r).essential_preserves_cover (inj r) live (((net r).mem_onScope _ ((net r).view x)).mp weak)

end ZhukCSP.Simplified
