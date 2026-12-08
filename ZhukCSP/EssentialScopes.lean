import ZhukCSP.ConstraintCovers

namespace ZhukCSP.Table

variable {V A : Type} (q : Table V A) (D : Domains V A)

def essentialColumn (i : Fin q.arity) : Prop :=
  ∃ x ∈ q.typedRows D, ∃ y : q.Local D, y ∉ q.typedRows D ∧ ∀ j, j ≠ i → x j = y j

/-- Agreement on all essential coordinates determines the relation on the
product of the stated domains. Replace the remaining coordinates one at a time. -/
theorem agree_essential {x y : q.Local D} (agree : ∀ i, q.essentialColumn D i → x i = y i)
    (hx : x ∈ q.typedRows D) : y ∈ q.typedRows D := by
  classical
  let z (U : Finset (Fin q.arity)) (j) := if j ∈ U then y j else x j
  have inside (U) : z U ∈ q.typedRows D := by
    induction U using Finset.induction_on with
    | empty => simpa [z] using hx
    | insert i U new ih =>
      have same (j) (e : j ≠ i) : z U j = z (insert i U) j := by simp [z,e]
      by_contra bad
      have hi := agree i ⟨z U,ih,z (insert i U),bad,same⟩
      have eqn : z U = z (insert i U) := by
        funext j; by_cases e : j = i
        · subst j; simp [z,new,hi]
        · exact same j e
      exact bad (eqn ▸ ih)
  simpa [z] using inside Finset.univ

noncomputable local instance : Fintype {i // q.essentialColumn D i} := Fintype.ofFinite _

noncomputable def essentialEnumeration : Fin (Fintype.card {i // q.essentialColumn D i}) ≃ {i // q.essentialColumn D i} :=
  (Fintype.equivFin _).symm

noncomputable def essentialTable [Fintype A] : Table V A :=
  let c (i) := (q.essentialEnumeration D i).val
  q.projectOn D (q.scope ∘ c) c

noncomputable def essentialView [Fintype A] (x : q.Local D) : (q.essentialTable D).Local D :=
  fun i => x (q.essentialEnumeration D i).val

theorem essential_rows [Fintype A] (distinct : Function.Injective q.scope) (x : q.Local D) :
    q.essentialView D x ∈ (q.essentialTable D).typedRows D ↔ x ∈ q.typedRows D := by
  classical
  let c i := (q.essentialEnumeration D i).val
  change (fun i => (x (c i)).val) ∈ Finset.filter _ Finset.univ ↔ _
  constructor
  · intro hit
    obtain ⟨t,valid,eqn⟩ := (Finset.mem_filter.mp hit).2
    let y (i) : DomainAt D (q.scope i) := ⟨t i,valid.2.1 i⟩
    apply q.agree_essential D (x := y) _ valid.1
    intro j hj; let i := (q.essentialEnumeration D).symm ⟨j,hj⟩
    have e : c i = j := congrArg Subtype.val ((q.essentialEnumeration D).apply_symm_apply ⟨j,hj⟩)
    exact Subtype.ext (e ▸ (congrFun eqn i).symm)
  · intro hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => (x i).val,
      ⟨hx,fun i => (x i).property,fun i j e => congrArg (fun l => (x l).val) (distinct e)⟩,rfl⟩

theorem essential_scope_injective [Fintype A] (distinct : Function.Injective q.scope) :
    Function.Injective (q.essentialTable D).scope := fun _ _ h =>
  (q.essentialEnumeration D).injective (Subtype.ext (distinct h))

theorem essential_columns [Fintype A] (distinct : Function.Injective q.scope) (i : Fin (q.essentialTable D).arity) :
    (q.essentialTable D).essentialColumn D i := by
  let e := q.essentialEnumeration D
  obtain ⟨x,hx,y,hy,agree⟩ := (e i).property
  refine ⟨_,(q.essential_rows D distinct x).mpr hx,_,fun h => hy ((q.essential_rows D distinct y).mp h),?_⟩
  exact fun j ne => agree _ (fun same => ne (e.injective (Subtype.ext same)))

end ZhukCSP.Table
