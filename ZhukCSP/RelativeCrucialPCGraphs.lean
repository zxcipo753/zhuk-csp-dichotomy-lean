import ZhukCSP.RelativePCFactorPairs
import ZhukCSP.ConstraintCovers

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] [Nonempty I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {R : Set ((i : I) → Y i)} {B C : ∀ i, Subalg (Y i)}

/-- The PC case of Lemma 38. On the entire original relation a crucial
row imposes exactly one isomorphism between PC-type ambient quotients.
Coordinates outside these two occurrences are dummy. -/
theorem relative_crucial_pc_graph (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (pc : ∀ i, MultiStep .pc (C i) (B i))
    (parent : ∀ i a, a ∈ (B i).elts → ∃ x ∈ R, (∀ j, x j ∈ (B j).elts) ∧ x i = a)
    (miss : ¬ ∃ x ∈ R, ∀ i, x i ∈ (C i).elts) {t} (pins : ∀ i, t i ∈ (C i).elts)
    (key : t ∈ relationCover (singleAlg (piOp fun i => (Y i).op)) R) :
    ∃ i j, i ≠ j ∧ ∃ (F : Factor (Y i)) (G : Factor (Y j)) (e : F.target ≃ G.target),
      DividingType.pc.matches F.target ∧ DividingType.pc.matches G.target ∧
      (∀ u ∈ (B i).elts, ∀ v ∈ (B i).elts, congruenceStar F.kernel u v) ∧
      (∀ u ∈ (B j).elts, ∀ v ∈ (B j).elts, congruenceStar G.kernel u v) ∧
      R = {x | e (F.map (x i)) = G.map (x j)} := by
  classical
  obtain ⟨i,j,ne,F,G,e,hom,l,r,bs,cs,rows,out⟩ := relative_pc_factor_pair cl sub base pc parent t pins miss
  let S := {x : (k : I) → Y k | e (F.map (x i)) = G.map (x j)}
  have inc : R ⊆ S := fun x hx => rows x hx
  have closed : IsSubuniverse (singleAlg (piOp fun k => (Y k).op)) S := by
    intro k x h
    change e (F.map ((Y i).op (fun l => x l i))) = G.map ((Y j).op (fun l => x l j))
    exact (congrArg e (F.hom k _)).trans ((hom k _).trans ((congrArg G.target.op (funext h)).trans (G.hom k _).symm))
  exact ⟨i,j,ne,F,G,e,l,r,bs,cs,Classical.byContradiction (fun diff => out (key S closed (lt_of_le_of_ne inc diff)))⟩

omit [Fintype I] [Nonempty I] [∀ i, Nonempty (Y i)] in
/-- On either active column the shared-tail relation is exactly the
quotient kernel. The orientation can be reversed by using the inverse graph. -/
theorem graph_shared_tail [DecidableEq I] {i j : I} (ne : i ≠ j) (F : Factor (Y i)) (G : Factor (Y j))
    (e : F.target ≃ G.target) (rows : R = {x | e (F.map (x i)) = G.map (x j)})
    (onto : ∀ a, ∃ x ∈ R, x i = a) (a b : Y i) :
    (∃ x ∈ R, x i = a ∧ Function.update x i b ∈ R) ↔ F.kernel.r a b := by
  constructor
  · rintro ⟨x,hx,rfl,ry⟩
    have h := (Set.ext_iff.mp rows x).mp hx
    have k := (Set.ext_iff.mp rows _).mp ry
    change e (F.map (x i)) = G.map (x j) at h
    change e (F.map (Function.update x i b i)) = G.map (Function.update x i b j) at k
    rw [Function.update_self,Function.update_of_ne ne.symm] at k
    exact e.injective (h.trans k.symm)
  · intro h; obtain ⟨x,hx,xa⟩ := onto a
    refine ⟨x,hx,xa,(Set.ext_iff.mp rows _).mpr ?_⟩
    have source := (Set.ext_iff.mp rows _).mp hx
    change e (F.map (Function.update x i b i)) = G.map (Function.update x i b j)
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact (congrArg e (congrArg F.map xa |>.trans h)).symm.trans source

omit [Nonempty I] [∀ i, Nonempty (Y i)] in
theorem graph_two_essential_columns [DecidableEq I] {i j : I} (ne : i ≠ j) (F : Factor (Y i)) (G : Factor (Y j))
    (e : F.target ≃ G.target) (rows : R = {x | e (F.map (x i)) = G.map (x j)})
    (essential : ∀ k, ∃ x ∈ R, ∃ a, Function.update x k a ∉ R) : Fintype.card I = 2 := by
  have cover (k : I) : k=i ∨ k=j := by
    by_contra! h
    obtain ⟨x,hx,a,out⟩ := essential k
    apply out
    have r := (Set.ext_iff.mp rows _).mp hx
    apply (Set.ext_iff.mp rows _).mpr
    change e (F.map (Function.update x k a i)) = G.map (Function.update x k a j)
    change e (F.map (x i)) = G.map (x j) at r
    simpa only [Function.update_of_ne h.1.symm,Function.update_of_ne h.2.symm] using r
  have all : (Finset.univ : Finset I) = {i,j} := by ext k; simp [cover k]
  rw [← Finset.card_univ,all,Finset.card_pair ne]

end ZhukCSP.Simplified

