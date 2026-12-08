import ZhukCSP.DividingCongruences

namespace ZhukCSP.Simplified

structure Subalg (X : StrategyCarrier m) where
  elts : Set X
  live : elts.Nonempty
  closed : IsSubuniverse (algebra X) elts

namespace Subalg

variable {X Y : StrategyCarrier m}

noncomputable abbrev alg (B : Subalg X) := X.sub B.elts B.closed

def full (X : StrategyCarrier m) [Nonempty X] : Subalg X :=
  ⟨Set.univ,Set.univ_nonempty,fun _ _ _ => trivial⟩

def image (B : Subalg X) {f : X → Y} (h : X.Hom Y f) : Subalg Y :=
  ⟨f '' B.elts,B.live.image f,image_closed h B.closed⟩

def preimage (B : Subalg Y) {f : X → Y} (h : X.Hom Y f) (onto : Function.Surjective f) : Subalg X where
  elts := f ⁻¹' B.elts
  live := by obtain ⟨b,hb⟩ := B.live; obtain ⟨a,rfl⟩ := onto b; exact ⟨a,hb⟩
  closed := by
    intro s x hx
    change f ((algebra X).op s x) ∈ B.elts
    rw [h s x]
    exact B.closed s _ hx

@[ext] theorem ext {B C : Subalg X} (eqn : B.elts = C.elts) : B = C := by cases B; cases C; congr

end Subalg

inductive LocalType | ba | central | strong
  deriving DecidableEq

def LocalType.block (T : LocalType) (X : StrategyCarrier m) (C : Set X) : Prop :=
  match T with
  | .ba => BinaryAbsorbs (algebra X) C
  | .central => Central (algebra X) C
  | .strong => ∃ G ⊆ C, G.Nonempty ∧ BinaryAbsorbs (algebra X) G ∧ Central (algebra X) G

/-- S-freeness excludes a proper simultaneous binary absorber and center. -/
def SFree (X : StrategyCarrier m) :=
  ∀ C : Set X, C.Nonempty → BinaryAbsorbs (algebra X) C → Central (algebra X) C → C = Set.univ

def BACFree (X : StrategyCarrier m) :=
  BinaryFree (algebra X) ∧ ∀ C : Set X, Central (algebra X) C → C.Nonempty → C = Set.univ

theorem BACFree.sFree {X : StrategyCarrier m} (h : BACFree X) : SFree X :=
  fun C ne ba _ => h.1 C ba ne

inductive StrongType | localStep (T : LocalType) | factor (T : DividingType)

def universalCongruence (M : Alg S A) : Congruence M :=
  { toSetoid := ⊤, compat := fun _ _ _ _ => trivial }

/-- A step specifies a congruence on the original carrier, even after the
current parent has been restricted several times. -/
def StepAt {X : StrategyCarrier m} (T : StrongType) (σ : Congruence (algebra X)) (C B : Subalg X) : Prop :=
  C.elts ⊂ B.elts ∧ match T with
  | .localStep t => (∀ a b, σ.r a b) ∧ t.block B.alg (Subtype.val ⁻¹' C.elts)
  | .factor t => ∃ F : Factor X, (∀ a b, σ.r a b ↔ F.map a = F.map b) ∧ t.matches F.target ∧
      (∀ a ∈ B.elts, ∀ b ∈ B.elts, congruenceStar (equalityCongruence (algebra F.target)) (F.map a) (F.map b)) ∧
      BACFree (B.image F.hom).alg ∧ ∃ q, C.elts = {x ∈ B.elts | F.map x = q}

def Step {X : StrategyCarrier m} (T : StrongType) (C B : Subalg X) :=
  ∃ σ, StepAt T σ C B

inductive Strong {X : StrategyCarrier m} : Subalg X → Subalg X → Prop
  | refl (B) : Strong B B
  | cons {C E B T} (edge : Step T C E) (earlier : Strong E B) : Strong C B

theorem Strong.subset {X : StrategyCarrier m} {B C : Subalg X} (h : Strong C B) : C.elts ⊆ B.elts := by
  induction h with
  | refl => exact Set.Subset.rfl
  | cons e _ ih => obtain ⟨_,small,_⟩ := e; exact small.subset.trans ih

theorem Strong.trans {X : StrategyCarrier m} {B C D : Subalg X} (h : Strong C B) (g : Strong B D) :
    Strong C D := by
  induction h with
  | refl => exact g
  | cons edge _ ih => exact .cons edge (ih g)

/-- MT means a finite intersection of T-blocks. The empty family gives
the parent. Inclusion-minimality among such intersections is a separate property. -/
def MultiStep {X : StrategyCarrier m} (T : DividingType) (C B : Subalg X) :=
  ∃ (n : Nat) (F : Fin n → Subalg X), (∀ i, Step (.factor T) (F i) B) ∧
    ∀ x, x ∈ C.elts ↔ x ∈ B.elts ∧ ∀ i, x ∈ (F i).elts

theorem MultiStep.refl {X : StrategyCarrier m} (T : DividingType) (B : Subalg X) : MultiStep T B B :=
  ⟨0,Fin.elim0,(fun i => i.elim0),fun _ => ⟨fun h => ⟨h,fun i => i.elim0⟩,And.left⟩⟩

end ZhukCSP.Simplified
