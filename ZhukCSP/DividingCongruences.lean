import ZhukCSP.CentralImages
import ZhukCSP.StrategyCarriers
import ZhukCSP.BridgeExamples

namespace ZhukCSP.Simplified

abbrev algebra (X : StrategyCarrier m) := singleAlg X.op

/-- A presentation of a global quotient by its surjective structure map. -/
structure Factor (X : StrategyCarrier m) where
  target : StrategyCarrier m
  map : X → target
  hom : X.Hom target map
  onto : Function.Surjective map

def Factor.kernel {X : StrategyCarrier m} (F : Factor X) := kernelCongruence F.hom

noncomputable def factorOfCongruence (X : StrategyCarrier m) (σ : Congruence (algebra X)) :
    Factor X where
  target := ⟨Quotient σ.toSetoid,Fintype.ofFinite _,σ.quotAlg.op (),
    special_wnu_image X.special (fun s x => quotient_hom σ s x) Quotient.mk_surjective⟩
  map := Quotient.mk σ.toSetoid
  hom := quotient_hom σ
  onto := Quotient.mk_surjective

theorem factor_kernel_iff {X : StrategyCarrier m} (σ : Congruence (algebra X)) (a b : X) :
    (factorOfCongruence X σ).kernel.r a b ↔ σ.r a b := ⟨Quotient.exact,Quotient.sound⟩

def Factor.precomp {X Y : StrategyCarrier m} (F : Factor Y) {f : X → Y}
    (hom : X.Hom Y f) (onto : Function.Surjective f) : Factor X :=
  ⟨F.target,F.map ∘ f,StrategyCarrier.hom_comp F.hom hom,F.onto.comp onto⟩

/-- On the quotient, equality is the congruence under study. The same
prime and the same compatible four-place relation work on all star blocks.
Their dimensions may differ and may be zero. -/
def LinearEquality (Q : StrategyCarrier m) : Prop :=
  IrreducibleCongruence (equalityCongruence (algebra Q)) ∧
    ∃ (δ : Congruence (algebra Q)), (∀ x y, δ.r x y ↔ congruenceStar (equalityCongruence (algebra Q)) x y) ∧
    ∃ (p : Nat), p.Prime ∧ ∃ S : Q → Q → Q → Q → Prop,
      (∀ a b c d, (∀ j, S (a j) (b j) (c j) (d j)) → S (Q.op a) (Q.op b) (Q.op c) (Q.op d)) ∧
      (∀ a b c d, S a b c d → δ.r a b ∧ δ.r a c ∧ δ.r a d) ∧
      ∀ a, ∃ (n : Nat) (e : {b : Q // δ.r a b} ≃ (Fin n → ZMod p)),
        ∀ x y z t, S x.val y.val z.val t.val ↔ e x - e y = e z - e t

inductive DividingType | dividing | linear | pc
  deriving DecidableEq

def DividingType.matches (T : DividingType) (Q : StrategyCarrier m) : Prop :=
  IrreducibleCongruence (equalityCongruence (algebra Q)) ∧
    match T with
    | .dividing => True
    | .linear => LinearEquality Q
    | .pc => ¬ LinearEquality Q

theorem dividing_classification (Q : StrategyCarrier m) :
    DividingType.dividing.matches Q ↔ DividingType.linear.matches Q ∨ DividingType.pc.matches Q := by
  classical
  exact ⟨fun h => (Classical.em _).elim (fun g => Or.inl ⟨h.1,g⟩) (fun g => Or.inr ⟨h.1,g⟩),
    fun h => h.elim (fun g => ⟨g.1,trivial⟩) (fun g => ⟨g.1,trivial⟩)⟩

def PerfectLinear {X : StrategyCarrier m} (σ : Congruence (algebra X)) : Prop :=
  IrreducibleCongruence σ ∧ ∃ p, p.Prime ∧ Nonempty (PrimeBridgeLabel σ p)

end ZhukCSP.Simplified
