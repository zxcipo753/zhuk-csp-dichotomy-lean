import ZhukCSP.CornerStrategyStages

namespace ZhukCSP.StrategyStage

variable {P V A : Type} [Fintype P] [Nonempty P] [Fintype A]
    {H : StrategyStage V A m → Prop} {S F : StrategyStage V A m}
    {R : Set (P → A)} {label : P → V} {cut : Set P}

def visibleCorners (P : Type) : Set (Bool × P) := {j | j.1 = false}

/-- Carry the three old rows through a strategy and complete their corner
in the final linear blocks. A linear intermediate step here uses the actual
projections of the corner formula for its hidden occurrences. -/
theorem projected_threeCopy_meets_linear
    (path : ProjectedPrefix H (cornerRows R cut) (label ∘ Prod.snd) (visibleCorners P) S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    {C : (i : P) → Set (DomainAt F.domains (label i))} (lin : ∀ i, LinearStrategyBlock (F.op _) (C i))
    (a : (i : P) → DomainAt F.domains (label i)) (pins : ∀ i, a i ∈ C i) {b : P → A}
    (inside : S.Fits label b) (first : spliceTuple cut (fun i => (a i).val) b ∈ R) (middle : b ∈ R)
    (lastRow : spliceTuple cut b (fun i => (a i).val) ∈ R) :
    ∃ x : (i : P) → DomainAt F.domains (label i), (fun i => (x i).val) ∈ R ∧ ∀ i, x i ∈ C i := by
  classical
  let O := visibleCorners P
  let B (j : O) := C j.val.2
  let z (j : Bool × P) := if j.1 then b j.2 else (a j.2).val
  have old : S.Fits (label ∘ Prod.snd) z := by
    rintro ⟨t,i⟩; cases t with
    | false => exact path.toPrefix.inside.subset (a i).property
    | true => exact inside i
  have pin : F.Pinned (label ∘ Prod.snd) O B z := by
    rintro ⟨⟨t,i⟩,ht⟩
    change t = false at ht; subst t; exact ⟨a i,pins i,rfl⟩
  have blocks (j : O) : (StrategyKind.linear (k := m+2)).Block (F.op (label j.val.2)) (B j) :=
    (lin _).sumFiber (F.special _).1.2.1 ⟨a _,pins _⟩
  obtain ⟨y,hy,fy,py⟩ := path.pinned_final
    (fun T h => cornerRows_subdirect (sd T h) cut) (fun T h => cornerRows_closed (cl T h) cut)
    blocks ⟨z,cornerRows_of_corners first middle lastRow,old,pin⟩
  apply cornerExtension_meets_linear_box (R := {x : (i : P) → DomainAt F.domains (label i) | (fun i => (x i).val) ∈ R})
    (fun i => (F.special (label i)).1.2.1) (cl _ path.toPrefix.last) (cornerRows_typed hy fy) lin
  intro i
  obtain ⟨c,hc,eqn⟩ := py ⟨(false,i),rfl⟩
  exact (show c = ⟨y (false,i),fy (false,i)⟩ from Subtype.ext eqn) ▸ hc

/-- Nonlinear prefixes allow arbitrary intermediate domain choices of their
respective type. -/
inductive NonlinearPrefix [Finite B] (H : StrategyStage W B n → Prop) :
    StrategyStage W B n → StrategyStage W B n → Prop
  | nil (T) (h : H T) : NonlinearPrefix H T T
  | cons {T U F} (h : H T) (e : Edge T U) (nl : e.kind ≠ .linear)
      (p : NonlinearPrefix H U F) : NonlinearPrefix H T F

theorem NonlinearPrefix.projected (p : NonlinearPrefix H S F) (T : Set (Q → A)) (l : Q → V) (O : Set Q) :
    ProjectedPrefix H T l O S F := by
  induction p with
  | nil S h => exact .nil S h
  | cons h e nl _ ih => exact .cons h e (fun eqn => (nl eqn).elim) ih

/-- Lemma 8.28 along any finite sequence of binary, central and PC steps
followed by a linear reduction. The three old rows need only fit the initial
stage. Subdirectness along the prefix refers to the original relation. -/
theorem zhuk_8_28_nonlinear_prefix (path : NonlinearPrefix H S F)
    (sd : ∀ T, H T → T.SubdirectAt label R) (cl : ∀ T, H T → T.ClosedAt label R)
    {C : (i : P) → Set (DomainAt F.domains (label i))} (lin : ∀ i, LinearStrategyBlock (F.op _) (C i))
    (a : (i : P) → DomainAt F.domains (label i)) (pins : ∀ i, a i ∈ C i) {b : P → A}
    (inside : S.Fits label b) (first : spliceTuple cut (fun i => (a i).val) b ∈ R) (middle : b ∈ R)
    (lastRow : spliceTuple cut b (fun i => (a i).val) ∈ R) :
    ∃ x : (i : P) → DomainAt F.domains (label i), (fun i => (x i).val) ∈ R ∧ ∀ i, x i ∈ C i :=
  projected_threeCopy_meets_linear (path.projected ..) sd cl lin a pins inside first middle lastRow

end ZhukCSP.StrategyStage
