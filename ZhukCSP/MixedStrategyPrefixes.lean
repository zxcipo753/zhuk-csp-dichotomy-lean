import ZhukCSP.MixedStrategyIntersection

namespace ZhukCSP

/-- A strategy stage carries the operations on its actual variable domains. -/
structure StrategyStage (V A : Type) (m : Nat) where
  domains : Domains V A
  op : ∀ v, Op (DomainAt domains v) (m+2)
  special : ∀ v, SpecialWNU (op v)

namespace StrategyStage
variable {S T U : StrategyStage V A m}

/-- The operation on the smaller domains is the restriction of the parent operation. -/
structure Inside (T S : StrategyStage V A m) : Prop where
  subset : T.domains ⊆ S.domains
  hom : ∀ v, AlgHom (singleAlg (T.op v)) (singleAlg (S.op v)) (domainIncl subset v)

theorem Inside.refl (S : StrategyStage V A m) : S.Inside S := ⟨fun _ h => h,fun _ _ _ => rfl⟩

theorem Inside.trans (ht : U.Inside T) (hs : T.Inside S) : U.Inside S := by
  refine ⟨ht.subset.trans hs.subset,fun v s x => ?_⟩
  exact (congrArg (domainIncl hs.subset v) (ht.hom v s x)).trans (hs.hom v s _)

/-- Coordinate predicates for an actual reduction. Linear predicates use
the prime-kernel saturation condition on the parent. -/
def DomainBlock [Finite A] (K : StrategyKind (m+2)) (w : Op A (m+2)) (C : Set A) : Prop :=
  match K with
  | .linear => LinearStrategyBlock w C
  | .binary t => BinaryBlock (singleAlg w) t C Set.univ
  | .central => IsCentral w C
  | .pc => PCSubuniverse w C

theorem domainBlock_typed [Finite A] {K : StrategyKind (m+2)} {w : Op A (m+2)} (hw : Idempotent w)
    {C : Set A} (h : DomainBlock K w C) (ne : C.Nonempty) : K.Block w C := by
  cases K with
  | linear => exact h.sumFiber hw ne
  | binary | central | pc => exact h

structure Edge [Finite A] (S T : StrategyStage V A m) extends T.Inside S where
  kind : StrategyKind (m+2)
  typed : ∀ v, DomainBlock kind (S.op v) (domainFiber S.domains T.domains v)

/-- A finite sequence of genuine typed domain restrictions. The predicate
records the consistency property required at each stage of an application. -/
inductive Prefix [Finite A] (H : StrategyStage V A m → Prop) : StrategyStage V A m → StrategyStage V A m → Prop
  | nil (S : StrategyStage V A m) (head : H S) : Prefix H S S
  | cons {S T F : StrategyStage V A m} (head : H S) (edge : Edge S T) (tail : Prefix H T F) : Prefix H S F

theorem Prefix.first [Finite A] {H} (p : Prefix H S T) : H S := by cases p <;> assumption

theorem Prefix.last [Finite A] {H} (p : Prefix H S T) : H T := by induction p <;> assumption

theorem Prefix.inside [Finite A] {H} (p : Prefix H S T) : T.Inside S := by
  induction p with
  | nil => exact Inside.refl _
  | cons _ edge _ ih => exact ih.trans edge.toInside

variable {P : Type} (label : P → V) (R : Set (P → A))

def Fits (S : StrategyStage V A m) (x : P → A) := ∀ i, (label i,x i) ∈ S.domains

/-- Every value of every occurrence extends to a full tuple in the stage.
An inhabited tuple is recorded also for formulas without occurrences. -/
def SubdirectAt (S : StrategyStage V A m) :=
  (∃ x ∈ R, S.Fits label x) ∧ ∀ i (a : DomainAt S.domains (label i)),
    ∃ x ∈ R, S.Fits label x ∧ x i = a.val

def ClosedAt (S : StrategyStage V A m) :=
  IsSubuniverse (singleAlg (piOp (fun i => S.op (label i))))
    {x | (fun i => (x i).val) ∈ R}

theorem fits_mono {x : P → A} (inside : T.Inside S) (h : T.Fits label x) : S.Fits label x :=
  fun i => inside.subset (h i)

end StrategyStage
end ZhukCSP
