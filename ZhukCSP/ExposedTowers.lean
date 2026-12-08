import ZhukCSP.TwoSideStrategyDescent
import ZhukCSP.ExposedWitnesses
import ZhukCSP.Theorem826

namespace ZhukCSP.StrategyStage

open StrategyCarrier

variable {P V A : Type} [Fintype P] [Nonempty P] [Fintype A]
    {J S F : StrategyStage V A m} {H : StrategyStage V A m → Prop}
    {R : Set (P → A)} {label : P → V} {O : Set P}

noncomputable abbrev exposedCarrier (O : Set P) (cl : J.ClosedAt label R) (js : S.Inside J) :
    StrategyCarrier m := ⟨Exposed J S R label O,Fintype.ofFinite _,exposedOp cl js,exposed_special cl js⟩

theorem Prefix.exposedTower (p : Prefix H S F) (cl : J.ClosedAt label R) (js : S.Inside J)
    (sd : ∀ T, H T → T.SubdirectAt label R) : ∃ n,
    Tower (X := exposedCarrier O cl (p.inside.trans js)) (Y := exposedCarrier O cl js)
      (exposedIncl p.inside) n := by
  induction p with
  | nil => exact ⟨0,.nil _⟩
  | @cons S T F hs e q ih =>
    obtain ⟨n,t⟩ := ih (e.toInside.trans js)
    have inj : Function.Injective (exposedIncl (J := J) (R := R) (label := label) (O := O) e.toInside) :=
      fun _ _ eqn => Subtype.ext (congrArg (fun z : Exposed J S R label O => z.val) eqn)
    exact ⟨n+1,.cons (X := exposedCarrier O cl js) (Y := exposedCarrier O cl (e.toInside.trans js))
      (Z := exposedCarrier O cl (q.inside.trans (e.toInside.trans js)))
      (i := exposedIncl e.toInside) (j := exposedIncl q.inside)
      (exposedIncl_hom cl js e.toInside) inj
      (exposed_edge_range cl js e (sd _ hs) (sd _ q.first).1) t⟩

/-- Restrict only the exposed columns. The two endpoint descriptions use
the raw occurrence values, so the other side of a cut has independent rows. -/
theorem Prefix.exposedFlag (p : Prefix H J F) (cl : J.ClosedAt label R)
    (sd : ∀ T, H T → T.SubdirectAt label R) {C : (i : P) → Set (DomainAt F.domains (label i))}
    (lin : ∀ i, SumFiber (F.op _) (C i)) (O : Set P) :
    ∃ n, ∃ E : AffineFlag (exposedCarrier O cl (Inside.refl J)) n,
      (∀ x, x ∈ E.before ↔ ∀ i ∈ O, (label i,(x.val i).val) ∈ F.domains) ∧
      ∀ x, x ∈ E.chosen ↔ F.Pinned label O (fun i => C i.val) (fun i => (x.val i).val) := by
  obtain ⟨n,t⟩ := p.exposedTower (O := O) cl (Inside.refl J) sd
  let T := exposedCarrier O cl p.inside
  let U : Set T := {x | ∀ i : O, exposedCoord x i ∈ C i.val}
  have u : SumFiber T.op U := SumFiber.inter_family (fun i : O =>
    (lin i.val).preimage (exposedCoord_hom cl p.inside i))
  let E : AffineFlag (exposedCarrier O cl (Inside.refl J)) n := ⟨T,exposedIncl p.inside,t,U,u⟩
  refine ⟨n,E,fun x => ?_,fun x => ?_⟩
  · exact ⟨fun ⟨y,ey⟩ => ey ▸ y.property.2, fun h => ⟨⟨x.val,x.property.1,h⟩,rfl⟩⟩
  · constructor
    · rintro ⟨y,hy,rfl⟩ i
      exact ⟨exposedCoord y i,hy i,rfl⟩
    · intro h
      have fit (i) (hi : i ∈ O) : (label i,(x.val i).val) ∈ F.domains := by
        obtain ⟨a,_,e⟩ := h ⟨i,hi⟩
        exact (congrArg (fun b => (label i,b) ∈ F.domains) e).mp a.property
      let y : T := ⟨x.val,x.property.1,fit⟩
      refine ⟨y,fun i => ?_,rfl⟩
      obtain ⟨a,ha,e⟩ := h i
      exact (congrArg (· ∈ C i.val) (show a = exposedCoord y i from Subtype.ext e)).mp ha

end ZhukCSP.StrategyStage
