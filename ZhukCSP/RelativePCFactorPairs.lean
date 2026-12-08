import ZhukCSP.RelativePCPinFamilies
import ZhukCSP.RelativeRowBoxes

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] [Nonempty I] {Y : I → StrategyCarrier m} [∀ i, Nonempty (Y i)]
    {R : Set ((i : I) → Y i)} {B C : ∀ i, Subalg (Y i)}

/-- In an infeasible MPC box, two original occurrences already have
incompatible quotient labels. Their actual ambient kernels on the row
algebra coincide. One-consistency is needed only on the parent box. -/
theorem relative_pc_factor_pair (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (root : ∀ i, Strong (B i) (Subalg.full (Y i)))
    (pc : ∀ i, MultiStep .pc (C i) (B i))
    (parent : ∀ i a, a ∈ (B i).elts → ∃ x ∈ R, (∀ j, x j ∈ (B j).elts) ∧ x i = a)
    (t : (i : I) → Y i) (ct : ∀ i, t i ∈ (C i).elts) (miss : ¬ ∃ x ∈ R, ∀ i, x i ∈ (C i).elts) :
    ∃ i j, i ≠ j ∧ ∃ (F : Factor (Y i)) (G : Factor (Y j)) (e : F.target ≃ G.target),
      F.target.Hom G.target e ∧ DividingType.pc.matches F.target ∧ DividingType.pc.matches G.target ∧
      (∀ u ∈ (B i).elts, ∀ v ∈ (B i).elts, congruenceStar F.kernel u v) ∧
      (∀ u ∈ (B j).elts, ∀ v ∈ (B j).elts, congruenceStar G.kernel u v) ∧
      (∀ x ∈ R, e (F.map (x i)) = G.map (x j)) ∧ e (F.map (t i)) ≠ G.map (t j) := by
  classical
  choose n U raw mem using pc
  let K := (i : I) × Fin (n i)
  choose σ st using fun k : K => raw k.1 k.2
  let W := rowAlgebra cl
  let ev (i : I) (x : W) := x.val i
  have h (i) : W.Hom (Y i) (ev i) := fun _ _ => rfl
  have s (i) : Function.Surjective (ev i) := fun y => by
    obtain ⟨x,rx,e⟩ := sub i y; exact ⟨⟨x,rx⟩,e⟩
  let bt i := ((mem i (t i)).mp (ct i)).1
  have fill (i) : ∃ x : W, (∀ j, ev j x ∈ (B j).elts) ∧ ev i x=t i := by
    obtain ⟨x,rx,bx,e⟩ := parent i _ (bt i); exact ⟨⟨x,rx⟩,bx,e⟩
  obtain ⟨a,ba,_⟩ := fill (Classical.choice (inferInstance : Nonempty I))
  let _ : Nonempty W := ⟨a⟩
  let P := subdirectBox B h s ⟨a,ba⟩
  have base (k : K) := strong_pull (h k.1) (s k.1) (root k.1)
  have edges (k : K) := stepAt_pull (h k.1) (s k.1) (st k)
  have pr : Strong P (Subalg.full W) := strong_family_meet _ (fun i => strong_pull (h i) (s i) (root i)) _
  let V (k : K) := (U k.1 k.2).preimage (h k.1) (s k.1)
  have atT (k : K) := ((mem k.1 _).mp (ct k.1)).2 k.2
  have hit (k : K) : (P.elts ∩ (V k).elts).Nonempty := by
    obtain ⟨x,px,e⟩ := fill k.1; exact ⟨x,px,(congrArg (· ∈ (U k.1 k.2).elts) e).mpr (atT k)⟩
  obtain ⟨k,l,bad⟩ : ∃ k l : K, ¬ ((V k).elts ∩ (V l).elts).Nonempty := by
    by_contra! all
    obtain ⟨x,px,cx⟩ := pc_family_inside_parent base edges pr (fun k x hx => hx k.1) hit all
    exact miss ⟨x.val,x.property,fun i => (mem i _).mpr ⟨px i,fun j => cx ⟨i,j⟩⟩⟩
  let F (k : K) := factorOfCongruence (Y k.1) (σ k)
  let A (k : K) := (F k).precomp (h k.1) (s k.1)
  have ker (k : K) : (F k).kernel = σ k := congruence_ext_rel (factor_kernel_iff _)
  have pin (k : K) : StepAt (.factor .pc) (F k).kernel (U k.1 k.2) (B k.1) := ker k |>.symm ▸ st k
  have typed (k : K) := (F k).step_matches (pin k)
  have pull (k : K) : StepAt (.factor .pc) (A k).kernel (V k) ((B k.1).preimage (h k.1) (s k.1)) :=
    stepAt_pull (h k.1) (s k.1) (pin k)
  obtain ⟨x,px,ux⟩ := hit k; obtain ⟨y,py,vy⟩ := hit l
  have lft := strict_pin_trace pr (base k) (fun _ hx => hx k.1) (pull k) ⟨x,px,ux⟩ ⟨y,py,fun v => bad ⟨y,v,vy⟩⟩
  have rgt := strict_pin_trace pr (base l) (fun _ hx => hx l.1) (pull l) ⟨y,py,vy⟩ ⟨x,px,fun v => bad ⟨x,ux,v⟩⟩
  have same := rigid_disjoint_factors pr lft rgt (fun ⟨z,u,v⟩ => bad ⟨z,u.2,v.2⟩)
    ((A k).rigid_of_nonlinear ((A k).irreducible_iff.mpr (typed k).1) (typed k).2)
  obtain ⟨e,hom,rel⟩ := (A k).iso_of_kernel (A l) same
  have fail : e ((F k).map (t k.1)) ≠ (F l).map (t l.1) := by
    intro eqn
    obtain ⟨z,pz,ez⟩ := fill k.1
    have zk : z ∈ (V k).elts := (congrArg (· ∈ (U k.1 k.2).elts) ez).mpr (atT k)
    have det : (F l).kernel.r (ev l.1 z) (t l.1) := (rel z).symm.trans ((congrArg (e ∘ (F k).map) ez).trans eqn)
    exact bad ⟨z,zk,factor_pin_stable (pin l) (pz l.1) (atT l) det⟩
  have diff : k.1 ≠ l.1 := by
    intro eqn; obtain ⟨z,pz,ez⟩ := fill k.1
    have other : ev l.1 z = t l.1 := eqn ▸ ez
    exact bad ⟨z,(congrArg (· ∈ (U k.1 k.2).elts) ez).mpr (atT k),(congrArg (· ∈ (U l.1 l.2).elts) other).mpr (atT l)⟩
  exact ⟨k.1,l.1,diff,F k,F l,e,hom,typed k,typed l,(dividing_tag_star (pin k)).2,
    (dividing_tag_star (pin l)).2,fun z rz => rel ⟨z,rz⟩,fail⟩

end ZhukCSP.Simplified

