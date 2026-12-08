import ZhukCSP.CornerWeakening
import ZhukCSP.StrategyAlternatives
import ZhukCSP.MinimalShapeDrop

namespace ZhukCSP.StrategyStage

variable {J V A : Type} [Fintype A] {S T F : StrategyStage V A m}

theorem Prefix.snoc {H} (p : Prefix H S T) (edge : Edge T F) (endH : H F) : Prefix H S F := by
  induction p with
  | nil _ h => exact .cons h edge (.nil _ endH)
  | cons h e _ ih => exact .cons h e (ih edge)

theorem MinimalHistory.snoc (p : MinimalHistory S T) (r : MinimalDomainStep T F.domains)
    (sub : F.Inside T) : MinimalHistory S F := by
  induction p with
  | nil => exact .cons r sub (.nil _)
  | cons st inc _ ih => exact .cons st inc (ih r sub)

/-- The affine branch of 9.8. The exterior solves the weaker table. A
single actual row at the critical table meets the same prime classes by
8.28. The other rows may use the exterior assignment unchanged. -/
theorem crucial_row_linear (q : Table V A) (N : J → Table V A) (cut : Set (Fin q.arity))
    (inj : Function.Injective q.scope) (i₀ : Fin q.arity)
    (p : Prefix (OneOn (Option.elim' q N)) S T)
    (no : ¬ T.NonlinearChoice) {s} (sol : NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) T.domains s)
    {u} [Nontrivial (DomainAt T.domains u)] :
    ∃ (E : Domains V A) (r : MinimalDomainStep T E), E ⊂ T.domains ∧
      r.kind = .linear ∧ OneConsistent (Option.elim' q N) E ∧
      NetworkSolution (Option.elim' (q.cornerTable S.domains cut) N) E s := by
  classical
  let a := fromTuple s sol.1
  let C := T.classBox a
  let E := boxDomains T.domains C
  have bf := (exclusions_of_no_choice no).1
  let r := T.classStep a bf
  have fit (v) : (v,s v) ∈ E := (mem_boxDomains (a v)).mpr ((primeKernel _).refl _)
  have direct (Z : StrategyStage V A m) (h : Z.OneOn (Option.elim' q N)) : Z.SubdirectAt q.scope (q.rows : Set _) := by
    have atI (i : Fin q.arity) (d : DomainAt Z.domains (q.scope i)) :
        ∃ x ∈ (q.rows : Set _), Z.Fits q.scope x ∧ x i = d.val := by
      obtain ⟨t,ht,e⟩ := h.1 _ d.property none i rfl
      exact ⟨t,ht.1,ht.2.1,e⟩
    obtain ⟨b,hb⟩ := h.2.1 (q.scope i₀)
    obtain ⟨t,ht,ft,_⟩ := atI i₀ ⟨b,hb⟩
    exact ⟨⟨t,ht,ft⟩,atI⟩
  obtain ⟨b,fb,first,middle,last⟩ := q.corner_witness cut p.inside.subset sol.1 (sol.2 none)
  have minC (v) : Minimal (fun U => U.Nonempty ∧ LinearStrategyBlock (T.op v) U) (C v) :=
    (minimal_linear_iff_class (T.special v).1.2.1 (a v) ((primeKernel _).refl _)).mpr rfl
  obtain ⟨x,hx,pins⟩ := zhuk_8_28 p direct (fun _ => p.first.2.2 none)
    (fun i => (minC (q.scope i)).1.2) (fun i => a (q.scope i)) (fun _ => (primeKernel _).refl _)
    fb cut first middle last
  have reduced := r.one_of_rows p.last.2.2 p.last.1 (fun k => by
    cases k with
    | none => exact ⟨fun i => (x i).val,hx,fun i => (mem_boxDomains _).mpr (pins i),fun _ _ e => congrArg (fun k => (x k).val) (inj e)⟩
    | some j => exact ⟨s ∘ (N j).scope,sol.2 (some j),fun _ => fit _,fun _ _ e => congrArg s e⟩)
  exact ⟨E,r,strict_of_proper_pin r.subset (proper_class_of_no_choice no (a u))
    (fun b h => (mem_boxDomains b).mp h),rfl,reduced,fit,sol.2⟩

end ZhukCSP.StrategyStage
