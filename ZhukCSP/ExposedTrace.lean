import ZhukCSP.ExposedWitnesses

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Nonempty P] [Fintype A] {J S N F : StrategyStage V A m}
    {H : StrategyStage V A m → Prop} {K : StrategyKind (m+2)} {R : Set (P → A)} {label : P → V} {O : Set P}

def fullPin (N : StrategyStage V A m) : Set (Exposed J S R label O) :=
  {x | N.Fits label (fun i => (x.val i).val)}

/-- On the initial relation the hidden and exposed copies of the first
reduction form one box, with projections onto the actual old domains. -/
theorem initial_fullPin (cl : J.ClosedAt label R) (sd : J.SubdirectAt label R) (e : Edge J N)
    (hit : ∃ x ∈ R, N.Fits label x) :
    e.kind.Block (exposedOp (O := O) cl (Inside.refl J)) (fullPin N) := by
  classical
  let := Fintype.ofFinite (Exposed J J R label O)
  let f (i : P) (x : Exposed J J R label O) := x.val i
  have hom (i) : AlgHom (singleAlg (exposedOp cl (Inside.refl J))) (singleAlg (J.op (label i))) (f i) :=
    fun _ _ => rfl
  have onto (i) : Function.Surjective (f i) := by
    intro a; obtain ⟨x,hx,h,eqn⟩ := sd.2 i a
    exact ⟨⟨fromTuple x h,hx,fun p _ => h p⟩,Subtype.ext eqn⟩
  obtain ⟨x,hx,h⟩ := hit
  let a : Exposed J J R label O := ⟨fromTuple x (fits_mono label e.toInside h),hx,fun p _ => e.subset (h p)⟩
  exact e.kind.box (exposed_special cl (Inside.refl J)) (fun i => J.special (label i)) hom onto
    (fun i => domainBlock_typed (J.special _).1.2.1 (e.typed _) ⟨f i a,h i⟩) ⟨a,h⟩

/-- A common full tuple at the last stage makes every intermediate trace
inhabited. Each step restricts only the exposed coordinates of the old rows. -/
theorem Prefix.trace_fullPin (cl : J.ClosedAt label R) (support : ∀ S, H S → S.SubdirectAt label R)
    (p : Prefix H S F) (js : S.Inside J)
    (hit : ∃ x ∈ R, F.Fits label x ∧ N.Fits label x)
    (typed : K.Block (exposedOp (O := O) cl js) (fullPin N)) :
    K.Block (exposedOp (O := O) cl (p.inside.trans js)) (fullPin N) := by
  classical
  induction p with
  | nil => exact typed
  | @cons S T F head edge tail ih =>
    let := Fintype.ofFinite (Exposed J S R label O)
    obtain ⟨x,hx,hF,hN⟩ := hit
    have hT := fits_mono label tail.inside hF
    let a : Exposed J T R label O := ⟨fromTuple x (fits_mono label (edge.toInside.trans js) hT),
      hx,fun i _ => hT i⟩
    have hr := exposed_edge_range (O := O) cl js edge (support _ head) ⟨x,hx,hT⟩
    exact ih (edge.toInside.trans js) ⟨x,hx,hF,hN⟩ (K.trace (exposed_special cl js)
      (exposed_special cl (edge.toInside.trans js)) (exposedIncl_hom cl js edge.toInside) hr typed ⟨a,hN⟩)

end ZhukCSP.StrategyStage
