import ZhukCSP.ScopedCrucialSelection

namespace ZhukCSP.Simplified.ScopedSelection

variable {V J A : Type} [Fintype A] {D : Domains V A} {net : J → Table V A} {w : ∀ v, Op (DomainAt D v) n}
    (F : ScopedSelection net D w)

/-- Retain the original table presentation at every unchanged relation.
Values outside the declared domains may differ from the typed cylinder. -/
noncomputable def literal (k : F.Index) : Table V A := by
  classical exact if F.rel k = (net (F.origin k)).typedRows D then net (F.origin k) else F.table k

theorem literal_closed (cl : ∀ r, (net r).CompatibleOn D w) (k) : (F.literal k).CompatibleOn D w := by
  classical
  unfold literal
  split <;> first | exact cl _ | exact F.compatible k

noncomputable def literalCover : ExpandedCover net D F.literal D where
  parent := id
  domain _ _ := Iff.rfl
  row k := by
    classical
    unfold literal
    split
    · exact .weak (F.origin k) id (fun _ => rfl) (fun _ _ e => e) (fun _ h => h)
    · exact F.cover.row k

theorem literal_semantics (k) (x : DomainAssignment D) :
    ((F.literal k).Satisfied x.values ↔ (F.table k).Satisfied x.values) ∧
    (((F.literal k).cover w).Satisfied x.values ↔ ((F.table k).cover w).Satisfied x.values) := by
  classical
  unfold literal
  split
  · rename_i eqn
    let r := net (F.origin k)
    have same : (F.table k).typedRows D = F.rel k := Set.ext (fun a => r.mem_onScope (F.rel k) a)
    constructor
    · exact ((r.mem_onScope (F.rel k) (r.view x)).trans ((Set.ext_iff.mp eqn) (r.view x))).symm
    · exact ((r.mem_onScope _ (r.view x)).trans (by
        change r.view x ∈ relationCover _ (r.typedRows D) ↔ (F.table k).view x ∈ relationCover _ ((F.table k).typedRows D)
        rw [same,eqn]; rfl)).trans (((F.table k).mem_onScope _ ((F.table k).view x)).symm)
  · exact ⟨Iff.rfl,Iff.rfl⟩

theorem literal_crucial {U : Set (DomainAssignment D)} (c : CrucialRows F.table D w U) : CrucialRows F.literal D w U := by
  refine ⟨fun ⟨x,bx,sx⟩ => c.1 ⟨x,bx,fun k => (F.literal_semantics k x).1.mp (sx k)⟩,fun k => ?_⟩
  obtain ⟨x,bx,rest,all⟩ := c.2 k
  exact ⟨x,bx,fun j ne => (F.literal_semantics j x).1.mpr (rest j ne),(F.literal_semantics k x).2.mpr all⟩

/-- The entire marked subinstance embeds simultaneously and literally in
the selected crucial weakening. Different marked rows retain different indices. -/
theorem retains_marked {U : Set (DomainAssignment D)} (c : CrucialRows F.table D w U)
    (P : Set J) (weak : ∀ r ∈ P, ∃ x ∈ U, (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    ∃ f : P ↪ F.Index, ∀ r, F.literal (f r) = net r.val := by
  classical
  choose k origin same using fun r : P => F.retains c.1 r.val (weak r.val r.property)
  let f : P ↪ F.Index := ⟨k,fun {r s} eqn => Subtype.ext ((origin r).symm.trans ((congrArg F.origin eqn).trans (origin s)))⟩
  exact ⟨f,fun r => by change F.literal (k r) = _; rw [literal,ite_eq_left (same r),origin]⟩

end ZhukCSP.Simplified.ScopedSelection
