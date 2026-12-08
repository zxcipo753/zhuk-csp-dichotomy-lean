import ZhukCSP.MixedStrategyPrefixes

namespace ZhukCSP.StrategyStage

variable {P V A : Type} {J S T : StrategyStage V A m} {R : Set (P → A)} {label : P → V} {O : Set P}

/-- All positions satisfy the row formula in J. Only the exposed positions
must already lie in S. Distinct occurrences can carry the same variable label. -/
def Exposed (J S : StrategyStage V A m) (R : Set (P → A)) (label : P → V) (O : Set P) :
    Set ((i : P) → DomainAt J.domains (label i)) :=
  {x | (fun i => (x i).val) ∈ R ∧ ∀ i ∈ O, (label i,(x i).val) ∈ S.domains}

def fromTuple (x : P → A) (h : J.Fits label x) : (i : P) → DomainAt J.domains (label i) :=
  fun i => ⟨x i,h i⟩

theorem exposed_closed (cl : J.ClosedAt label R) (js : S.Inside J) :
    IsSubuniverse (singleAlg (piOp (fun i => J.op (label i)))) (Exposed J S R label O) := by
  intro s x hx
  refine ⟨cl s x (fun k => (hx k).1),fun i hi => ?_⟩
  let z (k : Fin (m+2)) : DomainAt S.domains (label i) := ⟨(x k i).val,(hx k).2 i hi⟩
  have e := congrArg Subtype.val (js.hom (label i) s z)
  exact e ▸ (S.op (label i) z).property

def exposedOp (cl : J.ClosedAt label R) (js : S.Inside J) : Op (Exposed J S R label O) (m+2) :=
  subOp (exposed_closed cl js)

theorem exposed_special [Nonempty P] (cl : J.ClosedAt label R) (js : S.Inside J) :
    SpecialWNU (exposedOp (O := O) cl js) :=
  special_wnu_subOp (special_wnu_pi (fun i => J.special (label i))) (exposed_closed cl js)

def exposedCoord (x : Exposed J S R label O) (i : O) : DomainAt S.domains (label i.val) :=
  ⟨(x.val i.val).val,x.property.2 i i.property⟩

theorem exposedCoord_hom (cl : J.ClosedAt label R) (js : S.Inside J) (i : O) :
    AlgHom (singleAlg (exposedOp cl js)) (singleAlg (S.op (label i.val)))
      (fun x => exposedCoord x i) := fun s x =>
  Subtype.ext (congrArg Subtype.val (js.hom (label i.val) s (fun j => exposedCoord (x j) i))).symm

theorem exposedCoord_onto (js : S.Inside J) (sd : S.SubdirectAt label R) (i : O) :
    Function.Surjective (fun x : Exposed J S R label O => exposedCoord x i) := by
  intro a
  obtain ⟨x,hx,h,e⟩ := sd.2 i a
  exact ⟨⟨fromTuple x (fits_mono label js h),hx,fun p _ => h p⟩,Subtype.ext e⟩

def exposedIncl (le : T.Inside S) (x : Exposed J T R label O) : Exposed J S R label O :=
  ⟨x.val,x.property.1,fun i h => le.subset (x.property.2 i h)⟩

theorem exposedIncl_hom (cl : J.ClosedAt label R) (js : S.Inside J) (st : T.Inside S) :
    AlgHom (singleAlg (exposedOp (O := O) cl (st.trans js))) (singleAlg (exposedOp cl js))
      (exposedIncl st) := fun _ _ => rfl

theorem exposedIncl_range (st : T.Inside S) : Set.range (exposedIncl (J := J) (R := R) (label := label)
    (O := O) st) = {x | ∀ i : O, exposedCoord x i ∈ domainFiber S.domains T.domains (label i.val)} := by
  ext x
  exact ⟨fun ⟨y,e⟩ => e ▸ (fun i => y.property.2 i i.property),fun h =>
    ⟨⟨x.val,x.property.1,fun i hi => h ⟨i,hi⟩⟩,rfl⟩⟩

/-- The range of a visible restriction has the type of its constituent
coordinate blocks, even when many hidden coordinates stay unrestricted. -/
theorem exposed_edge_range [Fintype P] [Nonempty P] [Fintype A] (cl : J.ClosedAt label R)
    (js : S.Inside J) (st : Edge S T) (sd : S.SubdirectAt label R)
    (hit : ∃ x ∈ R, T.Fits label x) : st.kind.Block (exposedOp (O := O) cl js)
      (Set.range (exposedIncl st.toInside)) := by
  classical
  let := Fintype.ofFinite O
  let := Fintype.ofFinite (Exposed J S R label O)
  obtain ⟨a,ha,atT⟩ := hit
  let x : Exposed J S R label O := ⟨fromTuple a (fits_mono label (st.toInside.trans js) atT),
    ha,fun i _ => st.subset (atT i)⟩
  rw [exposedIncl_range]
  exact st.kind.box (exposed_special cl js) (fun i => S.special (label i.val))
    (exposedCoord_hom cl js) (exposedCoord_onto js sd)
    (fun i => domainBlock_typed (S.special _).1.2.1 (st.typed _) ⟨exposedCoord x i,atT i⟩)
    ⟨x,fun i => atT i⟩

end ZhukCSP.StrategyStage
