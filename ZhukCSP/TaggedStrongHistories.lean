import ZhukCSP.SupportedStrongSteps
import ZhukCSP.IncidenceAdjacency

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {A B C : Subalg X}

/-- A strong history retaining the actual ambient congruence of every step. -/
inductive TaggedHistory {X : StrategyCarrier m} (A : Subalg X) : Subalg X → Type
  | root : TaggedHistory A A
  | next {B C T σ} (past : TaggedHistory A B) (edge : StepAt T σ C B) : TaggedHistory A C

def TaggedHistory.length {A : Subalg X} : {B : Subalg X} → TaggedHistory A B → Nat
  | _, .root => 0
  | _, .next p _ => p.length + 1

def TaggedHistory.kernel {A : Subalg X} : {B : Subalg X} → TaggedHistory A B → Congruence (algebra X)
  | _, .root => universalCongruence _
  | _, .next (σ := σ) p _ => infCongruence p.kernel σ

theorem TaggedHistory.strong (h : TaggedHistory A B) : Strong B A := by
  induction h with
  | root => exact .refl _
  | next _ edge ih => exact .cons ⟨_,edge⟩ ih

theorem Strong.tagged (h : Strong B A) : Nonempty (TaggedHistory A B) := by
  induction h with
  | refl => exact ⟨.root⟩
  | cons edge _ ih => obtain ⟨σ,st⟩ := edge; exact ⟨.next ih.some st⟩

theorem TaggedHistory.fixed (h : TaggedHistory A B) (x y : X) (hx : x ∈ B.elts) (hy : y ∈ B.elts) :
    h.kernel.r x y := by
  induction h with
  | root => trivial
  | @next E C T σ _ e ih =>
    refine ⟨ih (e.1.subset hx) (e.1.subset hy),?_⟩
    obtain ⟨_,st⟩ := e
    cases T with
    | localStep t => exact st.1 _ _
    | factor t =>
      obtain ⟨F,ker,_,_,_,q,cls⟩ := st
      rw [cls] at hx hy
      exact (ker x y).mpr (hx.2.trans hy.2.symm)

abbrev Factor.label (F : Factor X) (B : Subalg X) (q : (B.image F.hom).alg) (x : X) := F.map x = q.val

theorem Factor.label_compatible (F : Factor X) (B : Subalg X) :
    Compatible (algebra (B.image F.hom).alg) (algebra X) (F.label B) :=
  fun s _ x h => (F.hom s x).trans (congrArg F.target.op (funext h))

def saturation (D : Subalg X) (θ : Congruence (algebra X)) : Set X :=
  {y | ∃ x ∈ D.elts, θ.r y x}

theorem Factor.support_label (F : Factor X) (B : Subalg X) :
    support (F.label B) = saturation B F.kernel := by
  ext x; constructor
  · rintro ⟨q,eqn⟩
    obtain ⟨y,hy,ey⟩ := q.property
    exact ⟨y,hy,eqn.trans ey.symm⟩
  · rintro ⟨y,hy,xy⟩
    exact ⟨⟨F.map y,y,hy,rfl⟩,xy⟩

/-- The common-class invariant at a single parent, for all congruences refining
the tags used to reach it. -/
def ParentLift (h : TaggedHistory A B) :=
  ∀ (F : Factor X) (K : Congruence (algebra X)),
    (∀ x ∈ B.elts, ∀ y ∈ B.elts,
      congruenceStar (equalityCongruence (algebra F.target)) (F.map x) (F.map y)) →
    BACFree (B.image F.hom).alg → (∀ x y, K.r x y → h.kernel.r x y) →
    (∃ x y, K.r x y ∧ F.map x ≠ F.map y) → ClassLift (F.label B) K B.elts

end ZhukCSP.Simplified

