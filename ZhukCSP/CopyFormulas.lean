import ZhukCSP.CrucialConstraints
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace ZhukCSP

/-- Finite conjunction of renamed copies of a relation. Each sort has one
free variable and its own finite collection of existentially bound copies. -/
structure CopyFormula (I : Type) where
  Hidden : I → Type
  Row : Type
  finiteHidden : ∀ i, Finite (Hidden i)
  finiteRow : Finite Row
  slot : Row → (i : I) → Option (Hidden i)

attribute [instance] CopyFormula.finiteHidden CopyFormula.finiteRow

namespace CopyFormula
variable {I : Type} {A : I → Type} (F G : CopyFormula I)

def read (x : (i : I) → A i) (h : (i : I) → F.Hidden i → A i) (r : F.Row) (i : I) :=
  (F.slot r i).elim (x i) (h i)

def defines (R : Set ((i : I) → A i)) : Set ((i : I) → A i) :=
  {x | ∃ h, ∀ r, F.read x h r ∈ R}

def atom (I : Type) : CopyFormula I :=
  ⟨fun _ => Empty,Unit,fun _ => inferInstance,inferInstance,fun _ _ => none⟩

theorem defines_atom (R : Set ((i : I) → A i)) : (atom I).defines R = R := by
  ext x; exact ⟨fun ⟨_,h⟩ => h (),fun h => ⟨fun _ e => e.elim,fun _ => h⟩⟩

theorem contains (R : Set ((i : I) → A i)) : R ⊆ F.defines R := by
  intro x hx; refine ⟨fun i _ => x i,fun r => ?_⟩
  have e : F.read x (fun i _ => x i) r = x := by
    funext i; simp only [read]; cases F.slot r i <;> rfl
  exact e.symm ▸ hx

/-- Substitute a fresh copy of G for every row of F. The pair of row
indices keeps the private variables of different occurrences distinct. -/
def subst : CopyFormula I where
  Hidden i := F.Hidden i ⊕ (F.Row × G.Hidden i)
  Row := F.Row × G.Row
  finiteHidden _ := inferInstance
  finiteRow := inferInstance
  slot r i := match G.slot r.2 i with
    | none => (F.slot r.1 i).map Sum.inl
    | some h => some (.inr (r.1,h))

theorem read_subst (x : (i : I) → A i) (h : (i : I) → (F.subst G).Hidden i → A i)
    (r : F.Row) (s : G.Row) : (F.subst G).read x h (r,s) =
      G.read (F.read x (fun i j => h i (.inl j)) r) (fun i j => h i (.inr (r,j))) s := by
  funext i
  simp only [read,subst]
  cases G.slot s i <;> cases F.slot r i <;> rfl

theorem defines_subst (R : Set ((i : I) → A i)) : (F.subst G).defines R = F.defines (G.defines R) := by
  classical
  ext x
  constructor
  · rintro ⟨h,rows⟩
    exact ⟨fun i j => h i (.inl j),fun r => ⟨fun i j => h i (.inr (r,j)),fun s =>
      (F.read_subst G x h r s) ▸ rows (r,s)⟩⟩
  · rintro ⟨h,rows⟩
    choose g good using rows
    let u (i) : (F.subst G).Hidden i → A i := Sum.elim (h i) (fun z => g z.1 i z.2)
    exact ⟨u,fun ⟨r,s⟩ => (F.read_subst G x u r s).symm ▸ good r s⟩

end CopyFormula
end ZhukCSP
