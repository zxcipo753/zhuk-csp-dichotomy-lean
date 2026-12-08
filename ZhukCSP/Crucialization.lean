import ZhukCSP.ConstraintCovers

namespace ZhukCSP

def InReduction (E : Domains V A) {D : Domains V A} (x : DomainAssignment D) :=
  ∀ v, (v,(x v).val) ∈ E

/-- A witness outside each crucial row satisfies every strict compatible
weakening on that scope and all the other constraints in the reduced domains. -/
def CrucialIn (net : J → Table V A) (D E : Domains V A) (w : ∀ v, Op (DomainAt D v) m) :=
  (¬ ∃ s, NetworkSolution net E s) ∧ ∀ r, ∃ x : DomainAssignment D, InReduction E x ∧
    (∀ k, k ≠ r → (net k).Satisfied x.values) ∧ (net r).view x ∉ (net r).typedRows D ∧
    (net r).view x ∈ relationCover (singleAlg (piOp fun i => w ((net r).scope i))) ((net r).typedRows D)

/-- T1 on tables with distinct scope variables. Cylindrical weakenings on
a smaller scope are included as relations on the old scope. -/
theorem exists_crucial_network [Fintype V] [Fintype A] [DecidableEq A]
    {net : J → Table V A} {D E : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (distinct : ∀ r, Function.Injective (net r).scope) (cl : ∀ r, (net r).CompatibleOn D w)
    (le : E ⊆ D) (inh : ∀ v, ∃ a, (v,a) ∈ E) (bad : ¬ ∃ s, NetworkSolution net E s) :
    ∃ (K : Type) (_ : Fintype K) (child : K → Table V A) (F : ExpandedCover net D child D),
      F.parent = id ∧ (∀ k, (child k).CompatibleOn D w) ∧
      (∀ k, ∃ r, (child k).arity = (net r).arity ∧ Set.range (child k).scope = Set.range (net r).scope) ∧
      CrucialIn child D E w := by
  classical
  let box : Set (DomainAssignment D) := {x | InReduction E x}
  choose a ha using inh
  have hb : box.Nonempty := ⟨fun v => ⟨a v,le (ha v)⟩,ha⟩
  let M (r : J) := singleAlg (piOp fun i => w ((net r).scope i))
  have hold (r) : IsSubuniverse (M r) ((net r).typedRows D) := fun _ => cl r
  have no : ¬ ∃ x ∈ box, ∀ r, (net r).view x ∈ (net r).typedRows D :=
    fun ⟨x,h,g⟩ => bad ⟨x.values,h,g⟩
  obtain ⟨L,_,none,_,rows⟩ := scoped_crucial_weakening
    (fun r => (net r).view) (fun r => (net r).view_onto (distinct r) (fun v => ⟨a v,le (ha v)⟩))
    M _ hold box hb no
  choose origin U sub closed eqn witness using fun k : L => rows k.val k.property
  let child (k : L) := (net (origin k)).onScope (U k)
  let F : ExpandedCover net D child D := {
    parent := id
    domain := fun _ _ => Iff.rfl
    row := fun k => .weak (origin k) id (fun _ => rfl) (fun _ _ h => h)
      (fun _ h => Table.valid_onScope _ (sub k) h) }
  have sat (k : L) (x : DomainAssignment D) : (child k).Satisfied x.values ↔ x ∈ k.val := by
    rw [eqn k]; exact (net (origin k)).mem_onScope (U k) ((net (origin k)).view x)
  have idRows (k : L) : (child k).typedRows D = U k := Set.ext (fun z => (net _).mem_onScope (U k) z)
  refine ⟨L,Fintype.ofFinite _,child,F,rfl,fun k => Table.compatible_onScope _ (closed k),
    fun k => ⟨origin k,rfl,rfl⟩,?_,?_⟩
  · rintro ⟨s,hs⟩
    let x : DomainAssignment D := fun v => ⟨s v,le (hs.1 v)⟩
    exact none ⟨x,hs.1,fun Q hQ => (sat ⟨Q,hQ⟩ x).mp (hs.2 _)⟩
  · intro k
    obtain ⟨x,hx,miss,rest,all⟩ := witness k
    refine ⟨x,hx,fun l ne => (sat l x).mpr (rest _ l.property (fun e => ne (Subtype.ext e))),?_,?_⟩
    · rw [idRows]; exact miss
    · intro Q hQ lt
      apply all Q hQ
      rwa [idRows] at lt

/-- For a crucial network, every constraint has a genuine least strict
compatible cover, witnessed by a reduced assignment of that network. -/
theorem CrucialIn.least_cover {net : J → Table V A} {D E : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (h : CrucialIn net D E w) (r : J) :
    let M := singleAlg (piOp fun i => w ((net r).scope i))
    IsLeast {Q | IsSubuniverse M Q ∧ (net r).typedRows D ⊂ Q} (relationCover M ((net r).typedRows D)) := by
  obtain ⟨x,_,_,miss,all⟩ := h.2 r
  exact critical_relation_cover ⟨_,all,miss⟩

end ZhukCSP
