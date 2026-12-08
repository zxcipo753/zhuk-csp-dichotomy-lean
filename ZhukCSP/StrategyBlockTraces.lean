import ZhukCSP.MixedBlockIntersections
import ZhukCSP.LinearStrategyBlocks

namespace ZhukCSP

/-- The binary term is shared by all coordinates of a binary reduction. -/
inductive StrategyKind (k : Nat)
  | binary (t : Term (oneOpSig k) (Fin 2))
  | central | pc | linear

def StrategyKind.Block [Finite A] (K : StrategyKind k) (w : Op A k) (U : Set A) : Prop :=
  match K with
  | .binary t => BinaryBlock (singleAlg w) t U Set.univ
  | .central => IsCentral w U
  | .pc => PCSubuniverse w U
  | .linear => SumFiber w U

theorem StrategyKind.closed [Finite A] {K : StrategyKind k} {w : Op A k} (hi : Idempotent w)
    {U : Set A} (h : K.Block w U) : IsSubuniverse (singleAlg w) U := by
  cases K with
  | binary => exact h.closed
  | central => exact central_subuniverse h
  | pc =>
    obtain ⟨_,θ,a,_,mem⟩ := h
    intro s x hx; apply (mem _).mpr; intro i
    exact (hi (a i)) ▸ (θ i).compat s x (fun _ => a i) (fun j => (mem _).mp (hx j) i)
  | linear =>
    obtain ⟨G,_,idem,f,c,hom,mem⟩ := h
    intro s x hx; apply (mem _).mpr
    exact (hom s x).trans ((congrArg (sumOp k) (funext (fun i => (mem _).mp (hx i)))).trans (idem c))

theorem pc_block_singleton_or_full [Finite A] [Nonempty A] {w : Op A k}
    (pc : PolynomiallyComplete (singleAlg w)) {C : Set A} (h : PCSubuniverse w C) (a : A) (ha : a ∈ C) :
    (∀ x ∈ C, x = a) ∨ C = Set.univ := by
  classical
  obtain ⟨n,θ,rep,_,mem⟩ := h
  by_cases all : ∀ i x y, (θ i).r x y
  · exact Or.inr (Set.eq_univ_iff_forall.mpr (fun x => (mem _).mpr (fun i => all i x _)))
  · push Not at all
    obtain ⟨i,x,y,sep⟩ := all
    have eqn := (pc_congruence_simple pc (θ i)).resolve_right (fun full => sep (full x y))
    exact Or.inl (fun b hb => eqn _ _ ((θ i).trans ((mem _).mp hb i) ((θ i).symm ((mem _).mp ha i))))

/-- On any one-of-four block each eligible PC coordinate is constant or
onto. In the linear case every PC fiber meets the block. -/
theorem StrategyKind.pc_coordinate [Fintype A] [Fintype B] [Nonempty B] {w : Op A (m+2)} {v : Op B (m+2)}
    (hw : SpecialWNU w) (hv : SpecialWNU v) (pc : PolynomiallyComplete (singleAlg v))
    (cf : CenterFree v) (bf : BinaryFree (singleAlg v)) {f : A → B}
    (hf : AlgHom (singleAlg w) (singleAlg v) f) (onto : Function.Surjective f)
    {K : StrategyKind (m+2)} {U : Set A} (h : K.Block w U) (a : A) (ha : a ∈ U) :
    (∀ x ∈ U, f x = f a) ∨ Function.Surjective (fun x : U => f x.val) := by
  have strong (g : AbsorberOrCenter w U) := g.onto ⟨a,ha⟩ hv cf bf hf onto
  cases K with
  | binary t => exact Or.inr (strong (.inl ⟨by decide,h.subset,h.closed,h.ambient,t,h.absorbs⟩))
  | central => exact Or.inr (strong (.inr h))
  | pc =>
    obtain one | all := pc_block_singleton_or_full pc (pc_image_block hw hv cf bf hf onto h ⟨a,ha⟩)
      (f a) ⟨a,ha,rfl⟩
    · exact Or.inl (fun x hx => one _ ⟨x,hx,rfl⟩)
    · exact Or.inr (fun b => by obtain ⟨x,hx,e⟩ := Set.eq_univ_iff_forall.mp all b; exact ⟨⟨x,hx⟩,e⟩)
  | linear =>
    right; intro b; obtain ⟨x,hx⟩ := onto b
    obtain ⟨z,hz,hu⟩ := nonlinear_meets_sumFiber hw (.inr (pc_hom_fiber hv hf onto pc bf cf b))
      ⟨x,hx⟩ h ⟨a,ha⟩
    exact ⟨⟨z,hu⟩,hz⟩

/-- Nonempty trace of a PC block after restricting to any one-of-four
image. Constant factors drop out, and each surviving factor is eligible. -/
theorem StrategyKind.pc_trace [Fintype A] [Finite X] {w : Op A (m+2)} {v : Op X (m+2)}
    (hw : SpecialWNU w) {g : X → A} (hg : AlgHom (singleAlg v) (singleAlg w) g)
    {K : StrategyKind (m+2)} (range : K.Block w (Set.range g)) {C : Set A}
    (pc : PCSubuniverse w C) (hit : (g ⁻¹' C).Nonempty) : PCSubuniverse v (g ⁻¹' C) := by
  classical
  obtain ⟨z,hz⟩ := hit
  obtain ⟨_,θ,c,good,mem⟩ := pc
  rw [show g ⁻¹' C = {x | ∀ i, (θ i).r (g x) (c i)} from Set.ext (fun _ => mem _)]
  apply pc_finite_inter (C := fun i => {x | (θ i).r (g x) (c i)}); intro i
  let f := Quotient.mk (θ i).toSetoid
  let op := (θ i).quotAlg.op ()
  let := Fintype.ofFinite (Quotient (θ i).toSetoid)
  let : Nonempty (Quotient (θ i).toSetoid) := ⟨f (g z)⟩
  have hf : AlgHom (singleAlg w) (singleAlg op) f := quotient_hom _
  have hv := special_wnu_image hw hf Quotient.mk_surjective
  rw [show {x | (θ i).r (g x) (c i)} = {x | (f ∘ g) x = f (c i)} from
    Set.ext (fun _ => ⟨Quotient.sound,Quotient.exact⟩)]
  obtain one | all := K.pc_coordinate hw hv (good i).1 (good i).2.2 (good i).2.1 hf
    Quotient.mk_surjective range (g z) ⟨z,rfl⟩
  · rw [show {x | (f ∘ g) x = f (c i)} = Set.univ from Set.eq_univ_iff_forall.mpr
      (fun x => (one _ ⟨x,rfl⟩).trans (Quotient.sound ((mem _).mp hz i)))]
    exact pc_univ v
  · apply pc_hom_fiber hv (fun s x => (congrArg f (hg s x)).trans (hf s _)) _ (good i).1 (good i).2.1 (good i).2.2
    intro b; obtain ⟨⟨_,x,rfl⟩,e⟩ := all b; exact ⟨x,e⟩

end ZhukCSP
