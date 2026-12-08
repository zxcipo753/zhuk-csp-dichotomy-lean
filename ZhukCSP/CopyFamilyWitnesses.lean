import ZhukCSP.SubconstraintCopies
import ZhukCSP.ThreeCopyPartitions

namespace ZhukCSP.CopyFormula

/-- The existential variables of a copy of a network consist of the
identified private boundary names and the separate private row witnesses. -/
abbrev Aux {B : Type} (F : CopyFormula B) (H : Type) := ((i : B) × F.Hidden i) ⊕ (F.Row × H)

def auxParent (F : CopyFormula B) : F.Aux H → B ⊕ H :=
  Sum.elim (fun q => .inl q.1) (fun q => .inr q.2)

def atRow (F : CopyFormula B) (r : F.Row) : B ⊕ H → B ⊕ F.Aux H :=
  Sum.elim (fun i => (F.slot r i).elim (.inl i) (fun a => .inr (.inl ⟨i,a⟩)))
    (fun h => .inr (.inr (r,h)))

theorem atRow_parent (F : CopyFormula B) (r : F.Row) (v : B ⊕ H) :
    Sum.elim Sum.inl F.auxParent (F.atRow r v) = v := by
  cases v with
  | inl i => dsimp [atRow]; cases F.slot r i <;> rfl
  | inr => rfl

theorem defines_iff_aux (F : CopyFormula B) (U : L → Table (B ⊕ H) A) (D : Domains (B ⊕ H) A)
    (a : (i : B) → DomainAt D (.inl i)) :
    a ∈ F.defines (boundaryRelation U D) ↔
      ∃ z : (h : F.Aux H) → DomainAt D (F.auxParent h), ∀ r j,
        (U j).Satisfied (Sum.elim (fun i => (a i).val) (fun h => (z h).val) ∘ F.atRow r) := by
  classical
  constructor
  · rintro ⟨b,rows⟩
    choose c hc using rows
    let z (h : F.Aux H) : DomainAt D (F.auxParent h) :=
      match h with | .inl ⟨i,k⟩ => b i k | .inr (r,i) => c r i
    refine ⟨z,fun r j => ?_⟩
    have eqn : Sum.elim (fun i => (a i).val) (fun h => (z h).val) ∘ F.atRow r =
        Sum.elim (fun i => (F.read a b r i).val) (fun h => (c r h).val) := by
      funext v; cases v with
      | inl i => dsimp [atRow,read]; cases F.slot r i <;> rfl
      | inr => rfl
    exact (congrArg (U j).Satisfied eqn).mpr (hc r j)
  · rintro ⟨z,rows⟩
    let b (i : B) (k : F.Hidden i) := z (.inl ⟨i,k⟩)
    refine ⟨b,fun r => ⟨fun h => z (.inr (r,h)),fun j => ?_⟩⟩
    have eqn : Sum.elim (fun i => (a i).val) (fun h => (z h).val) ∘ F.atRow r =
        Sum.elim (fun i => (F.read a b r i).val) (fun h => (z (.inr (r,h))).val) := by
      funext v; cases v with
      | inl i => dsimp [atRow,read]; cases F.slot r i <;> rfl
      | inr => rfl
    exact (congrArg (U j).Satisfied eqn).mp (rows r j)

end ZhukCSP.CopyFormula
