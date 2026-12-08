import ZhukCSP.OriginalParentStar
import ZhukCSP.CrucialColumnTypes

namespace ZhukCSP.Simplified

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {Y : I → StrategyCarrier m}
    [∀ i, Nonempty (Y i)] {R : Set ((j : I) → Y j)} {B C : ∀ j, Subalg (Y j)}

/-- Lemma 38 on every essential original column. One-consistency lifts any
two values of its parent domain to rows of the parent box. -/
theorem crucial_column_original_parent (cl : IsSubuniverse (singleAlg (piOp fun i => (Y i).op)) R)
    (sub : ∀ i y, ∃ x ∈ R, x i = y) (base : ∀ i, Strong (B i) (Subalg.full (Y i)))
    {t} (st : ∀ i, MultiStep t (C i) (B i))
    (parent : ∀ i a, a ∈ (B i).elts → ∃ x ∈ R, (∀ j, x j ∈ (B j).elts) ∧ x i = a)
    (miss : ¬ ∃ x ∈ R, ∀ j, x j ∈ (C j).elts) {z} (pins : ∀ j, z j ∈ (C j).elts)
    (key : z ∈ relationCover (singleAlg (piOp fun i => (Y i).op)) R)
    (i : I) (essential : ∃ x ∈ R, ∃ a, Function.update x i a ∉ R) :
    ∃ rect : cornerExtension {i} R = R, ParentStarTag t (B i) (rowColumnKernel cl sub i rect) := by
  classical
  have cz := pins i
  obtain ⟨_,_,_,membership⟩ := st i
  obtain ⟨v,rv,bv,vi⟩ := parent i _ ((membership _).mp cz).1
  obtain ⟨rect,typed⟩ := crucial_column_type cl sub base st parent miss pins key i essential
  let W := rowAlgebra cl
  let ev (x : W) := x.val i
  have hom : W.Hom (Y i) ev := fun _ _ => rfl
  have onto : Function.Surjective ev := fun a => by
    obtain ⟨x,rx,e⟩ := sub i a; exact ⟨⟨x,rx⟩,e⟩
  let θ := rowColumnKernel cl sub i rect
  let F := (factorOfCongruence (Y i) θ).precomp hom onto
  have ker (a b : W) : F.kernel.r a b ↔ (θ.pull hom).r a b := factor_kernel_iff θ (ev a) (ev b)
  obtain ⟨a,b,tail,col,star,off⟩ := crucial_column_star_pair cl sub i rect key (fun rz => miss ⟨z,rz,pins⟩) essential
  have eqn : F.kernel = θ.pull hom := congruence_ext_rel ker
  have irr : IrreducibleCongruence F.kernel := ⟨a,b,eqn.symm ▸ star,fun e => off ((ker _ _).mp e)⟩
  let L : Set I := {j | j ≠ i}
  obtain ⟨n,P,U,pr,multi,upper,lower⟩ := row_side_box cl sub B C base st L
    ⟨a.val,a.property,fun j hj => (tail j hj).symm ▸ pins j⟩
  let _ : Nonempty W := n
  let D := (C i).preimage hom onto
  have dr : Strong D (Subalg.full W) := strong_pull hom onto ((st i).strong_root (base i))
  have hit : (P.elts ∩ D.elts).Nonempty :=
    ⟨⟨v,rv⟩,(upper _).mpr (fun j _ => bv j),show v i ∈ (C i).elts from vi.symm ▸ cz⟩
  have ua := (lower a).mpr (fun j hj => (tail j hj).symm ▸ pins j)
  have db : b ∈ D.elts := show b.val i ∈ (C i).elts from col.symm ▸ cz
  have sep : MaximalSeparator U D F.kernel := by
    constructor
    · intro x ux y dy xy
      have rr := (column_kernel_update cl sub i rect x.property (ev y)).mp ((ker x y).mp xy)
      apply miss ⟨_,rr,?_⟩
      intro j; by_cases h : j=i
      · subst j; simpa only [Function.update_self] using (show ev y ∈ (C i).elts from dy)
      · simpa [Function.update_of_ne h] using (lower x).mp ux j h
    · intro τ le avoid c d cd; by_contra ne
      exact avoid a ua b db (star_below_larger le ⟨c,d,cd,ne⟩ a b (eqn.symm ▸ star))
  have tag := irreducible_separator_original_parent F pr dr multi hit sep irr
  refine ⟨rect,typed,fun x bx y by' => ?_⟩
  obtain ⟨a,ra,ba,ai⟩ := parent i x bx
  obtain ⟨b,rb,bb,bi⟩ := parent i y by'
  have pa := (upper (⟨a,ra⟩ : W)).mpr (fun j _ => ba j)
  have pb := (upper (⟨b,rb⟩ : W)).mpr (fun j _ => bb j)
  have edge := (star_pull_iff hom onto θ _ _).mp (eqn ▸ tag.2 _ pa _ pb)
  simpa only [ev,ai,bi] using edge

end ZhukCSP.Simplified
