import ZhukCSP.RootPCIntersections
import ZhukCSP.ConstraintCovers

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] {X : I → StrategyCarrier m} [∀ i, Nonempty (X i)]
    {R : Set ((i : I) → X i)}

/-- Read a minimal obstruction to a family of root MPC pins on two of
its original dividing factors. Multiple congruences on one variable are
allowed. Subdirectness forces the incompatible pair to use distinct variables. -/
theorem missing_pc_factor_pair (cl : IsSubuniverse (singleAlg (piOp fun i => (X i).op)) R)
    (ne : R.Nonempty) (onto : ∀ i a, ∃ x ∈ R, x i = a) (C : ∀ i, Subalg (X i))
    (multi : ∀ i, MultiStep .pc (C i) (Subalg.full (X i))) (t : (i : I) → X i) (pins : ∀ i, t i ∈ (C i).elts)
    (empty : ¬ ∃ x ∈ R, ∀ i, x i ∈ (C i).elts) :
    ∃ i j, i ≠ j ∧ ∃ (F : Factor (X i)) (H : Factor (X j)),
      BACFree F.target ∧ PolynomiallyComplete (algebra F.target) ∧
      BACFree H.target ∧ PolynomiallyComplete (algebra H.target) ∧
      ¬ ∃ x ∈ R, F.map (x i) = F.map (t i) ∧ H.map (x j) = H.map (t j) := by
  classical
  choose n U edges member using multi
  let K := (i : I) × Fin (n i)
  choose F non free pc q eqn using fun k : K => root_pc_factor (edges k.1 k.2)
  let g (k : K) (x : R) := (F k).map (x.val k.1)
  let M := singleAlg (subOp cl)
  let _ : Nonempty R := ne.to_subtype
  let _ (k : K) : Nonempty (F k).target := ⟨q k⟩
  have hh (k : K) : AlgHom M (algebra (F k).target) (g k) := fun s x => (F k).hom s _
  have sur (k : K) : Function.Surjective (g k) := by
    intro d; obtain ⟨b,rfl⟩ := (F k).onto d
    obtain ⟨x,hx,e⟩ := onto k.1 b; exact ⟨⟨x,hx⟩,congrArg (F k).map e⟩
  have atPin (k : K) : (F k).map (t k.1) = q k :=
    (Set.ext_iff.mp (eqn k) _).mp (((member _ _).mp (pins k.1)).2 k.2)
  have bad : ¬ ∀ k l : K, ∃ x : R, g k x = q k ∧ g l x = q l := by
    intro pairs
    obtain ⟨x,all⟩ := realize_pc_pairs (fun k => (F k).target.special) (fun k => (free k).relational)
      (fun k => (free k).1) (fun k _ _ => Or.inl (pc k)) hh sur q pairs
    exact empty ⟨x.val,x.property,fun i => (member i _).mpr ⟨trivial,fun j =>
      (Set.ext_iff.mp (eqn ⟨i,j⟩) _).mpr (all ⟨i,j⟩)⟩⟩
  push Not at bad
  obtain ⟨k,l,miss⟩ := bad
  have absent : ¬ ∃ x ∈ R, (F k).map (x k.1) = (F k).map (t k.1) ∧
      (F l).map (x l.1) = (F l).map (t l.1) := by
    rintro ⟨x,hx,h₁,h₂⟩; exact miss ⟨x,hx⟩ (h₁.trans (atPin k)) (h₂.trans (atPin l))
  refine ⟨k.1,l.1,fun same => ?_,F k,F l,free k,pc k,free l,pc l,absent⟩
  obtain ⟨x,hx,e⟩ := onto k.1 (t k.1)
  have e' : x l.1 = t l.1 := (congrArg (fun i => x i = t i) same).mp e
  exact absent ⟨x,hx,congrArg (F k).map e,congrArg (F l).map e'⟩

/-- The root PC case of Lemma 38 has an explicit normal form. A crucial
row is the inverse image of the graph of a bijection between two PC factors.
All other columns are dummy. -/
theorem critical_pc_row_graph (cl : IsSubuniverse (singleAlg (piOp fun i => (X i).op)) R)
    (ne : R.Nonempty) (onto : ∀ i a, ∃ x ∈ R, x i = a) (C : ∀ i, Subalg (X i))
    (multi : ∀ i, MultiStep .pc (C i) (Subalg.full (X i))) (t : (i : I) → X i) (pins : ∀ i, t i ∈ (C i).elts)
    (empty : ¬ ∃ x ∈ R, ∀ i, x i ∈ (C i).elts)
    (all : t ∈ relationCover (singleAlg (piOp fun i => (X i).op)) R) :
    ∃ i j, i ≠ j ∧ ∃ (F : Factor (X i)) (H : Factor (X j)) (e : F.target ≃ H.target),
      BACFree F.target ∧ PolynomiallyComplete (algebra F.target) ∧
      BACFree H.target ∧ PolynomiallyComplete (algebra H.target) ∧
      R = {x | e (F.map (x i)) = H.map (x j)} := by
  obtain ⟨i,j,diff,F,H,ff,pc,fh,ph,miss⟩ := missing_pc_factor_pair cl ne onto C multi t pins empty
  let P (a : F.target) (b : H.target) := ∃ x ∈ R, F.map (x i) = a ∧ H.map (x j) = b
  let _ : Nonempty F.target := ⟨F.map (t i)⟩
  let _ : Nonempty H.target := ⟨H.map (t j)⟩
  have cp : Compatible (algebra F.target) (algebra H.target) P := by
    intro s a b h; choose x hx ex ey using h
    exact ⟨_,cl s x hx,(F.hom s _).trans (congrArg F.target.op (funext ex)),
      (H.hom s _).trans (congrArg H.target.op (funext ey))⟩
  have sd : Subdirect P := by
    constructor
    · intro a; obtain ⟨b,rfl⟩ := F.onto a; obtain ⟨x,hx,e⟩ := onto i b
      exact ⟨_,x,hx,congrArg F.map e,rfl⟩
    · intro a; obtain ⟨b,rfl⟩ := H.onto a; obtain ⟨x,hx,e⟩ := onto j b
      exact ⟨_,x,hx,rfl,congrArg H.map e⟩
  obtain ⟨e,graph⟩ := (pc_binary_rectangularity F.target.special H.target.special ff.relational fh.relational
    ff.1 fh.1 pc ph cp sd).resolve_right (fun full => miss (full _ _))
  let U := {x : (i : I) → X i | P (F.map (x i)) (H.map (x j))}
  have contains : R ⊆ U := fun x hx => ⟨x,hx,rfl,rfl⟩
  have closed : IsSubuniverse (singleAlg (piOp fun i => (X i).op)) U := by
    intro s x hx
    have left := F.hom s (fun k => x k i)
    have right := H.hom s (fun k => x k j)
    exact (congrArg₂ P left right).mpr (cp s (fun k => F.map (x k i)) (fun k => H.map (x k j)) hx)
  have eqn : R = U := Classical.byContradiction (fun bad => miss (all U closed (lt_of_le_of_ne contains bad)))
  exact ⟨i,j,diff,F,H,e,ff,pc,fh,ph,eqn.trans (Set.ext fun _ => graph _ _)⟩

end ZhukCSP.Simplified
