import ZhukCSP.CopyFamilyWitnesses
import ZhukCSP.LiteralThreeCopy

namespace ZhukCSP.CopyFamily

variable {B H K J L A : Type} (G : K → CopyFormula B) (F : CopyFormula B)

/-- Keep the named source variables as exterior names. The additional
summand gives each unselected formula a disjoint set of private variables. -/
abbrev Outer (G : K → CopyFormula B) (H : Type) := (B ⊕ H) ⊕ ((k : K) × (G k).Aux H)
abbrev All (G : K → CopyFormula B) (F : CopyFormula B) (H : Type) := Outer G H ⊕ F.Aux H

def outerParent : Outer G H → B ⊕ H := Sum.elim id (fun q => (G q.1).auxParent q.2)
def parent : All G F H → B ⊕ H := Sum.elim (outerParent G) F.auxParent
def publicName (i : B) : Outer G H := .inl (.inl i)
def auxSite (k : K) : B ⊕ (G k).Aux H → Outer G H :=
  Sum.elim (publicName G) (fun h => .inr ⟨k,h⟩)
def chosenSite : B ⊕ F.Aux H → All G F H := Sum.elim (fun i => .inl (publicName G i)) Sum.inr

theorem outer_aux (k : K) (q : B ⊕ (G k).Aux H) :
    outerParent G (auxSite G k q) = Sum.elim Sum.inl (G k).auxParent q := by cases q <;> rfl

theorem parent_chosen (q : B ⊕ F.Aux H) :
    parent G F (chosenSite G F q) = Sum.elim Sum.inl F.auxParent q := by cases q <;> rfl

variable (N : J → Table B A) (U : L → Table (B ⊕ H) A)

def others : J ⊕ ((k : K) × ((G k).Row × L)) → Table (Outer G H) A :=
  Sum.elim (fun j => (N j).renameOn (publicName G))
    (fun q => (U q.2.2).renameOn (auxSite G q.1 ∘ (G q.1).atRow q.2.1))

def chosen (r : F.Row × L) : Table (All G F H) A :=
  (U r.2).renameOn (chosenSite G F ∘ F.atRow r.1)

/-- The family with one member distinguished is a literal covering of
the original CSP. This includes the rows outside the subconstraint. -/
def familyRows : RenamedRows (CornerNetwork.base N U)
    (CornerNetwork.base (others G N U) (chosen G F U)) (parent G F) where
  origin := Sum.elim (Sum.elim Sum.inl (fun q => .inr q.2.2)) (fun r => .inr r.2)
  site := Sum.elim (Sum.elim (fun _ v => .inl (.inl v))
    (fun q v => .inl (auxSite G q.1 ((G q.1).atRow q.2.1 v))))
    (fun r => chosenSite G F ∘ F.atRow r.1)
  sectionAt := by
    rintro (j | r) v
    · cases j with
      | inl => rfl
      | inr q => exact (outer_aux G q.1 _).trans ((G q.1).atRow_parent q.2.1 v)
    · exact (parent_chosen G F _).trans (F.atRow_parent r.1 v)
  table := by rintro ((j | q) | r) <;> rfl

def chosenRows : RenamedRows U (chosen G F U) (parent G F) where
  origin := Prod.snd
  site r := chosenSite G F ∘ F.atRow r.1
  sectionAt r v := (parent_chosen G F _).trans (F.atRow_parent r.1 v)
  table _ := rfl

end ZhukCSP.CopyFamily
