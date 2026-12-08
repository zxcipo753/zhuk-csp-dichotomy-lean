import ZhukCSP.DividingTypeIsomorphisms
import ZhukCSP.RelativeObstructionBridges

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X : StrategyCarrier m} [Nonempty X] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {f : ∀ i, X → Y i} {B U : ∀ i, Subalg (Y i)} {T : I → DividingType}
    {F : ∀ i, Factor (Y i)}

/-- With one rigid factor in a relative obstruction, every other global
factor map reads the same equivalence classes on the original rows. -/
theorem rigid_obstruction_kernels (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) (edge : ∀ i, StepAt (.factor (T i)) (F i).kernel (U i) (B i))
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts)
    (k : I) (rig : RigidDiagonal (equalityCongruence (algebra (F k).target))) :
    ∀ i x y, (F k).map (f k x) = (F k).map (f k y) ↔ (F i).map (f i x) = (F i).map (f i y) := by
  intro i
  by_cases eqn : k = i
  · subst i; exact fun _ _ => Iff.rfl
  obtain ⟨P,L,H,root,a,b,dis⟩ := pair_of_obstructed_pins (fun i => strong_pull (hom i) (onto i) (base i))
    (fun i => stepAt_pull (hom i) (onto i) (edge i)) miss deleted eqn
  exact rigid_disjoint_factors root a b dis (((F k).precomp (hom k) (onto k)).rigid_pull rig)

omit [Nonempty X] [∀ i, Nonempty (Y i)] in
/-- Once the factor maps have equal kernels on witnesses, an irredundant
infeasible family has arity two. The parents may all be different. -/
theorem common_kernel_obstruction_card (two : 2 ≤ Fintype.card I)
    (edge : ∀ i, StepAt (.factor (T i)) (F i).kernel (U i) (B i)) (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts)
    (k : I) (same : ∀ i x y, (F k).map (f k x) = (F k).map (f k y) ↔ (F i).map (f i x) = (F i).map (f i y)) :
    Fintype.card I = 2 := by
  classical
  by_contra size
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i,ik⟩ := exists_ne k
  have bound : ({k,i} : Finset I).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨j,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({k,i} : Finset I)) (t := Finset.univ)
    (by rw [Finset.card_univ]; omega)
  have kj : k ≠ j := fun e => out (e ▸ Finset.mem_insert_self _ _)
  have ij : i ≠ j := fun e => out (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x,bx,ux⟩ := deleted k
  obtain ⟨y,_,uy⟩ := deleted j
  obtain ⟨_,G,ker,_,_,_,q,cls⟩ := edge i
  have constant (z) (hz : f i z ∈ (U i).elts) := ((Set.ext_iff.mp cls _).mp hz).2
  have sep := (ker _ _).mpr ((constant x (ux i ik)).trans (constant y (uy i ij)).symm)
  have kx := factor_pin_stable (edge k) bx (uy k kj) ((same i x y).mpr sep)
  exact miss ⟨x,fun l => by by_cases e : l = k; exact e ▸ kx; exact ux l e⟩

/-- The PC alternative of Corollary 22 for any rigid ambient quotient. Its
graph is the joint image of the actual original rows, and all factors have the
same linearity status. Polynomially complete ambient targets are rigid. -/
theorem rigid_obstruction_graph (two : 2 ≤ Fintype.card I)
    (hom : ∀ i, X.Hom (Y i) (f i)) (onto : ∀ i, Function.Surjective (f i))
    (base : ∀ i, Strong (B i) (Subalg.full (Y i))) (edge : ∀ i, StepAt (.factor (T i)) (F i).kernel (U i) (B i))
    (miss : ¬ ∃ x, ∀ i, f i x ∈ (U i).elts)
    (deleted : ∀ k, ∃ x, f k x ∈ (B k).elts ∧ ∀ i, i ≠ k → f i x ∈ (U i).elts)
    (k : I) (rig : RigidDiagonal (equalityCongruence (algebra (F k).target))) :
    Fintype.card I = 2 ∧ ∀ i, ¬ LinearEquality (F i).target ∧
      ∃ e : (F k).target ≃ (F i).target, (F k).target.Hom (F i).target e ∧
        ∀ a b, e a = b ↔ ∃ x, (F k).map (f k x) = a ∧ (F i).map (f i x) = b := by
  have same := rigid_obstruction_kernels hom onto base edge miss deleted k rig
  refine ⟨common_kernel_obstruction_card two edge miss deleted k same,fun i => ?_⟩
  let L j := (F j).precomp (hom j) (onto j)
  have rel (x y) : (L k).kernel.r x y ↔ (L i).kernel.r x y := same i x y
  obtain ⟨e,he,diag⟩ := (L k).iso_of_kernel (L i) rel
  refine ⟨fun lin => linear_not_rigid (((L k).linear_iff_of_kernel (L i) rel).mpr lin) rig,e,he,fun a b => ?_⟩
  constructor
  · intro eqn; obtain ⟨x,hx⟩ := (L k).onto a
    exact ⟨x,hx,(diag x).symm.trans ((congrArg e hx).trans eqn)⟩
  · rintro ⟨x,rfl,rfl⟩; exact diag x

end ZhukCSP.Simplified

