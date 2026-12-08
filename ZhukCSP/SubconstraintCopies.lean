import ZhukCSP.CopyFormulas
import ZhukCSP.TaggedCoverRows

namespace ZhukCSP

/-- Project a network on disjoint boundary and private variables onto the
actual boundary domains. Private coordinates are existentially quantified. -/
def boundaryRelation (net : J → Table (I ⊕ H) A) (D : Domains (I ⊕ H) A) :
    Set ((i : I) → DomainAt D (.inl i)) :=
  {x | ∃ z : (h : H) → DomainAt D (.inr h), ∀ r, (net r).Satisfied
    (Sum.elim (fun i => (x i).val) (fun h => (z h).val))}

theorem boundaryRelation_iff {net : J → Table (I ⊕ H) A} {D : Domains (I ⊕ H) A}
    (x : (i : I) → DomainAt D (.inl i)) :
    x ∈ boundaryRelation net D ↔ ∃ s, NetworkSolution net D s ∧ ∀ i, s (.inl i) = (x i).val := by
  constructor
  · rintro ⟨z,rows⟩
    exact ⟨_,⟨Sum.rec (fun i => (x i).property) (fun h => (z h).property),rows⟩,fun _ => rfl⟩
  · rintro ⟨s,hs,eqn⟩
    let z (h : H) : DomainAt D (.inr h) := ⟨_,hs.1 (.inr h)⟩
    have e : Sum.elim (fun i => (x i).val) (fun h => (z h).val) = s :=
      funext (Sum.rec (fun i => (eqn i).symm) (fun _ => rfl))
    exact ⟨z,e.symm ▸ hs.2⟩

namespace CopyFormula
variable {I H A : Type} (F : CopyFormula I)

abbrev Var (H : Type) := ((i : I) × Option (F.Hidden i)) ⊕ (F.Row × H)

def parent : F.Var H → I ⊕ H := Sum.elim (fun p => .inl p.1) (fun p => .inr p.2)

def site (r : F.Row) : I ⊕ H → F.Var H :=
  Sum.elim (fun i => .inl ⟨i,F.slot r i⟩) (fun h => .inr (r,h))

theorem parent_site (r : F.Row) (v : I ⊕ H) : F.parent (F.site r v) = v := by cases v <;> rfl

def network (net : J → Table (I ⊕ H) A) (k : F.Row × J) : Table (F.Var H) A :=
  (net k.2).renameOn (F.site k.1)

noncomputable def domains [Finite I] [Finite H] [Finite A] (D : Domains (I ⊕ H) A) : Domains (F.Var H) A := by
  classical
  let := Fintype.ofFinite (F.Var H × A)
  exact Finset.univ.filter (fun z => (F.parent z.1,z.2) ∈ D)

theorem mem_domains [Finite I] [Finite H] [Finite A] {D : Domains (I ⊕ H) A} (v : F.Var H) (a : A) :
    (v,a) ∈ F.domains D ↔ (F.parent v,a) ∈ D := by classical simp [domains]

/-- Every child row is a literal renamed parent row. The private variables
of the parent formula are fresh for each row of the copy formula. -/
def covering [Finite I] [Finite H] [Finite A] (net : J → Table (I ⊕ H) A) (D : Domains (I ⊕ H) A) :
    ExpandedCover net D (F.network net) (F.domains D) where
  parent := F.parent
  domain := F.mem_domains
  row k := .weak k.2 id (fun i => F.parent_site k.1 _) (fun i j h => by
      change F.parent (F.site _ _) = F.parent (F.site _ _) at h
      simp only [parent_site] at h; exact congrArg (F.site _) h)
    (fun z hz => ⟨hz.1,fun i => (F.mem_domains _ _).mpr ((F.parent_site ..).symm ▸ hz.2.1 i),
      fun i j h => hz.2.2 i j (by
        change F.site k.1 ((net k.2).scope i) = F.site k.1 ((net k.2).scope j) at h
        simpa only [parent_site] using congrArg F.parent h)⟩)

theorem defines_network [Finite I] [Finite H] [Finite A] (net : J → Table (I ⊕ H) A)
    (D : Domains (I ⊕ H) A) (x : (i : I) → DomainAt D (.inl i)) :
    x ∈ F.defines (boundaryRelation net D) ↔
      ∃ s, NetworkSolution (F.network net) (F.domains D) s ∧ ∀ i, s (.inl ⟨i,none⟩) = (x i).val := by
  classical
  constructor
  · rintro ⟨h,rows⟩
    choose z good using rows
    let s : F.Var H → A := Sum.elim (fun p => (p.2.elim (x p.1) (h p.1)).val) (fun p => (z p.1 p.2).val)
    refine ⟨s,⟨?_,fun k => ?_⟩,fun _ => rfl⟩
    · intro v; apply (F.mem_domains _ _).mpr
      cases v with
      | inl p => exact (p.2.elim (x p.1) (h p.1)).property
      | inr p => exact (z p.1 p.2).property
    · have e : s ∘ F.site k.1 = Sum.elim (fun i => (F.read x h k.1 i).val) (fun b => (z k.1 b).val) :=
        funext (fun v => by cases v <;> rfl)
      exact (congrArg (net k.2).Satisfied e).mpr (good k.1 k.2)
  · rintro ⟨s,hs,free⟩
    let h (i : I) (b : F.Hidden i) : DomainAt D (.inl i) :=
      ⟨s (.inl ⟨i,some b⟩),(F.mem_domains (.inl ⟨i,some b⟩) _).mp (hs.1 _)⟩
    refine ⟨h,fun r => (boundaryRelation_iff _).mpr ⟨s ∘ F.site r,⟨fun v => ?_,fun j => hs.2 (r,j)⟩,?_⟩⟩
    · have hD := (F.mem_domains (F.site r v) _).mp (hs.1 (F.site r v))
      rwa [parent_site] at hD
    · intro i
      change s (.inl ⟨i,F.slot r i⟩) = ((F.slot r i).elim (x i) (h i)).val
      cases F.slot r i with | none => exact free i | some => rfl

end CopyFormula
end ZhukCSP
