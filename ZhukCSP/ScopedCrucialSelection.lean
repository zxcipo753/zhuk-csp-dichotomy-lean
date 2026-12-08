import ZhukCSP.CrucialCoverAlternative
import ZhukCSP.Crucialization

namespace ZhukCSP.Simplified

variable {V J A : Type} [Fintype V] [Fintype A] {D : Domains V A} {net : J → Table V A}
    {w : ∀ v, Op (DomainAt D v) n}

/-- A weakening on the original variables, with a chosen original scope
for every row. The row relations include the full cylinders on these scopes. -/
structure ScopedSelection (net : J → Table V A) (D : Domains V A) (w : ∀ v, Op (DomainAt D v) n) where
  Index : Type
  finite : Finite Index
  origin : Index → J
  rel : ∀ k, Set ((net (origin k)).Local D)
  includes : ∀ k, (net (origin k)).typedRows D ⊆ rel k
  closed : ∀ k, IsSubuniverse (singleAlg (piOp fun i => w ((net (origin k)).scope i))) (rel k)

noncomputable def ScopedSelection.table (F : ScopedSelection net D w) (k : F.Index) :
    Table V A := (net (F.origin k)).onScope (F.rel k)

def ScopedSelection.cover (F : ScopedSelection net D w) : ExpandedCover net D F.table D :=
  ⟨id,fun _ _ => Iff.rfl,fun k => .weak (F.origin k) id (fun _ => rfl) (fun _ _ h => h)
    (fun _ h => Table.valid_onScope _ (F.includes k) h)⟩

omit [Fintype V] in
theorem ScopedSelection.compatible (F : ScopedSelection net D w) (k : F.Index) :
    (F.table k).CompatibleOn D w := Table.compatible_onScope _ (F.closed k)

omit [Fintype V] in
theorem ScopedSelection.retains (F : ScopedSelection net D w) {box : Set (DomainAssignment D)}
    (missing : ¬ ∃ x ∈ box, x ∈ tableSolutions F.table D) (r : J)
    (weaken : ∃ x ∈ box, (∀ j, j ≠ r → (net j).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    ∃ k, F.origin k = r ∧ F.rel k = (net (F.origin k)).typedRows D := by
  classical
  by_contra no
  obtain ⟨x,bx,others,weak⟩ := weaken
  apply missing; refine ⟨x,bx,fun k => ?_⟩
  apply ((net (F.origin k)).mem_onScope _ ((net _).view x)).mpr
  by_cases e : F.origin k = r
  · subst r
    have strict := lt_of_le_of_ne (F.includes k) (fun eqn => no ⟨k,rfl,eqn.symm⟩)
    exact ((net _).mem_onScope _ ((net _).view x)).mp weak _ (F.closed k) strict
  · exact F.includes k (others _ e)

/-- Select a finite crucial weakening in any nonempty assignment box. The
row provenance and its exact relation remain available for induction. -/
theorem select_scoped_crucial (distinct : ∀ r, Function.Injective (net r).scope)
    (cl : ∀ r, (net r).CompatibleOn D w) {box : Set (DomainAssignment D)}
    (ne : box.Nonempty) (bad : ¬ ∃ x ∈ box, x ∈ tableSolutions net D) :
    ∃ F : ScopedSelection net D w, CrucialRows F.table D w box := by
  classical
  obtain ⟨a,ha⟩ := ne
  obtain ⟨L,_,none,_,rows⟩ := scoped_crucial_weakening
    (fun r => (net r).view) (fun r => (net r).view_onto (distinct r) (fun v => ⟨_,(a v).property⟩))
    (fun r => singleAlg (piOp fun i => w ((net r).scope i))) (fun r => (net r).typedRows D)
    (fun r _ => cl r) box ⟨a,ha⟩ bad
  choose r U sub closed eqn witness using fun k : L => rows k.val k.property
  let F : ScopedSelection net D w := ⟨L,inferInstance,r,U,sub,closed⟩
  have sat (k : L) (x : DomainAssignment D) : (F.table k).Satisfied x.values ↔ x ∈ k.val := by
    rw [eqn k]; exact (net _).mem_onScope _ _
  have typed (k : L) : (F.table k).typedRows D = U k := Set.ext (fun z => (net _).mem_onScope _ z)
  refine ⟨F,fun ⟨x,bx,sx⟩ => none ⟨x,bx,fun P hp => (sat ⟨P,hp⟩ x).mp (sx _)⟩,fun k => ?_⟩
  obtain ⟨x,bx,_,other,all⟩ := witness k
  refine ⟨x,bx,fun j ne => (sat j x).mpr (other _ j.property (fun e => ne (Subtype.ext e))),?_⟩
  apply ((F.table k).mem_onScope _ ((F.table k).view x)).mpr
  intro Q cq strict
  exact all Q cq ((typed k) ▸ strict)

end ZhukCSP.Simplified
