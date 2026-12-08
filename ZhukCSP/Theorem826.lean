import ZhukCSP.ExposedTrace

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Nonempty P] [Fintype A] {J N F : StrategyStage V A m}
    {H : StrategyStage V A m → Prop} {R : Set (P → A)} {label : P → V} {O : Set P}
    {L : StrategyKind (m+2)}

def Pinned (F : StrategyStage V A m) (label : P → V) (O : Set P)
    (C : (i : O) → Set (DomainAt F.domains (label i.val))) (x : P → A) :=
  ∀ i : O, ∃ a ∈ C i, a.val = x i

/-- Zhuk 8.26. An old solution with the pins can be moved through the
first reduction while keeping all the pins in their prescribed final blocks.
Subdirectness is required for full tuples on the strategy, before pinning. -/
theorem zhuk_8_26 (cl : J.ClosedAt label R) (support : ∀ S, H S → S.SubdirectAt label R)
    (head : H J) (e : Edge J N) (p : Prefix H N F) (mix : e.kind ≠ .linear ∨ L ≠ .linear)
    {C : (i : O) → Set (DomainAt F.domains (label i.val))}
    (blocks : ∀ i, L.Block (F.op (label i.val)) (C i))
    (old : ∃ x ∈ R, J.Fits label x ∧ F.Pinned label O C x) :
    ∃ y ∈ R, N.Fits label y ∧ F.Pinned label O C y := by
  classical
  let path := Prefix.cons head e p
  let inc := path.inside
  let X := Exposed J F R label O
  let op : Op X (m+2) := exposedOp cl inc
  let := Fintype.ofFinite X
  let := Fintype.ofFinite O
  have hF := support _ p.last
  obtain ⟨a,ha,fa⟩ := hF.1
  have nfit := fits_mono label p.inside fa
  have typed : e.kind.Block op (fullPin N) := path.trace_fullPin cl support (Inside.refl J)
    ⟨a,ha,fa,nfit⟩ (initial_fullPin cl (support _ head) e ⟨a,ha,nfit⟩)
  let asX (z : P → A) (hz : z ∈ R) (fz : F.Fits label z) : X :=
    ⟨fromTuple z (fits_mono label inc fz),hz,fun i _ => fz i⟩
  have ne : (fullPin N : Set X).Nonempty := ⟨asX a ha fa,nfit⟩
  obtain ⟨x,hx,jx,pins⟩ := old
  have visible (i : P) (hi : i ∈ O) : (label i,x i) ∈ F.domains := by
    obtain ⟨b,_,eb⟩ := pins ⟨i,hi⟩; exact eb ▸ b.property
  let oldX : X := ⟨fromTuple x jx,hx,visible⟩
  have inC (i : O) : exposedCoord oldX i ∈ C i := by
    obtain ⟨b,hb,eb⟩ := pins i
    exact (show b = exposedCoord oldX i from Subtype.ext eb) ▸ hb
  let res (i : O) : Set X := {z | exposedCoord z i ∈ C i}
  have typedC (i : O) : L.Block op (res i) := by
    let : Nonempty (DomainAt F.domains (label i.val)) := ⟨exposedCoord oldX i⟩
    have onto := exposedCoord_onto inc hF i
    have range : IsCentral (F.op (label i.val)) (Set.range (fun z : X => exposedCoord z i)) :=
      (Set.range_eq_univ.mpr onto) ▸ central_univ (F.special _)
    exact L.trace (L := .central) (F.special _) (exposed_special cl inc) (exposedCoord_hom cl inc i)
      range (blocks i) ⟨oldX,inC i⟩
  have each (i : O) : (fullPin N ∩ res i).Nonempty := by
    obtain ⟨z,hz,fz,eqn⟩ := hF.2 i (exposedCoord oldX i)
    refine ⟨asX z hz fz,fits_mono label p.inside fz,?_⟩
    change exposedCoord (asX z hz fz) i ∈ C i
    rw [show exposedCoord (asX z hz fz) i = exposedCoord oldX i from Subtype.ext eqn]; exact inC i
  obtain ⟨y,ny,cy⟩ := mixed_block_intersection (exposed_special cl inc) mix typed ne typedC ⟨oldX,inC⟩ each
  exact ⟨_,y.property.1,ny,fun i => ⟨exposedCoord y i,cy i,rfl⟩⟩

/-- Iterate 8.26 through an arbitrary mixed prefix for a nonlinear final
pin type. In particular every intermediate linear step is included. -/
theorem Prefix.pinned_final (support : ∀ S, H S → S.SubdirectAt label R)
    (cl : ∀ S, H S → S.ClosedAt label R) (p : Prefix H J F) (nonlinear : L ≠ .linear)
    {C : (i : O) → Set (DomainAt F.domains (label i.val))}
    (blocks : ∀ i, L.Block (F.op (label i.val)) (C i))
    (old : ∃ x ∈ R, J.Fits label x ∧ F.Pinned label O C x) :
    ∃ x ∈ R, F.Fits label x ∧ F.Pinned label O C x := by
  induction p with
  | nil => exact old
  | cons head e tail ih => exact ih blocks (zhuk_8_26 (cl _ head) support head e tail (.inr nonlinear) blocks old)

omit [Nonempty P] in
/-- The projected formula in 8.26 can have no variable occurrences. In
that case the original witness already fits every subsequent stage. -/
theorem zhuk_8_26_all_arities (cl : J.ClosedAt label R) (support : ∀ S, H S → S.SubdirectAt label R)
    (head : H J) (e : Edge J N) (p : Prefix H N F) (mix : e.kind ≠ .linear ∨ L ≠ .linear)
    {C : (i : O) → Set (DomainAt F.domains (label i.val))} (blocks : ∀ i, L.Block (F.op _) (C i))
    (old : ∃ x ∈ R, J.Fits label x ∧ F.Pinned label O C x) :
    ∃ y ∈ R, N.Fits label y ∧ F.Pinned label O C y := by
  cases isEmpty_or_nonempty P with
  | inl empty =>
    obtain ⟨x,hx,_,pin⟩ := old
    exact ⟨x,hx,fun i => isEmptyElim i,pin⟩
  | inr ne => exact zhuk_8_26 cl support head e p mix blocks old

end ZhukCSP.StrategyStage
