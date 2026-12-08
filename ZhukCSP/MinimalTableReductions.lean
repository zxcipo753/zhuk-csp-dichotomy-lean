import ZhukCSP.MinimalDividingClasses
import ZhukCSP.LocalTreeHistories

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m} {B C : Subalg X} {T : DividingType}

def MinimalMulti (T : DividingType) (C B : Subalg X) :=
  Minimal (fun U : Set X => ∃ E : Subalg X, E.elts = U ∧ MultiStep T E B) C.elts

/-- Minimal MT blocks are singletons whenever the relevant global
congruences separate the elements of the parent. -/
theorem singleton_of_separating (h : MinimalMulti T C B)
    (separates : ∀ a ∈ B.elts, ∀ b ∈ B.elts, a ≠ b → ∃ σ, DividesParent T B σ ∧ ¬ σ.r a b)
    {b} (hb : b ∈ C.elts) : C.elts = {b} := by
  ext a
  have eqn := minimal_multi_iff_class h hb
  constructor
  · intro ha
    obtain ⟨inB,all⟩ := (eqn a).mp ha
    exact Classical.byContradiction (fun ne => by
      obtain ⟨σ,s,out⟩ := separates a inB b ((eqn b).mp hb).1 ne
      exact out (all σ s))
  · rintro rfl; exact hb

def supportedValues {D E : Domains V A} (q : Table V A) (i : Fin q.arity) : Set (DomainAt D (q.scope i)) :=
  {a | ∃ row, q.Valid E row ∧ row i = a.val}

variable [Fintype A] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) (m+2)}
    (hw : ∀ v, SpecialWNU (w v)) (P C : ∀ v, Subalg (domainAlg hw v))

/-- The minimality argument in Lemma 31. The outstanding general input
is the MT type of each inhabited coordinate projection in 18(m1). -/
theorem minimal_table_projection (minimal : ∀ v, MinimalMulti T (C v) (P v))
    (projected : ∀ r, (∃ row, (net r).Valid (boxDomains D (fun v => (C v).elts)) row) →
      ∀ i, ∃ U : Subalg (domainAlg hw ((net r).scope i)),
        U.elts = supportedValues (D := D) (E := boxDomains D (fun v => (C v).elts)) (net r) i ∧
        MultiStep T U (P ((net r).scope i))) :
    let E := boxDomains D (fun v => (C v).elts)
    (∃ r, ¬ ∃ row, (net r).Valid E row) ∨ OneConsistent net E := by
  classical
  intro E
  by_cases h : ∀ r, ∃ row, (net r).Valid E row
  · right
    rintro ⟨v,a⟩ ha r i e
    change (net r).scope i = v at e
    subst v
    have raw : ((net r).scope i,a) ∈ D := (Finset.mem_filter.mp ha).1
    let z : DomainAt D ((net r).scope i) := ⟨a,raw⟩
    obtain ⟨U,eqn,multi⟩ := projected r (h r) i
    have sub : U.elts ⊆ (C ((net r).scope i)).elts := by
      intro b hb
      obtain ⟨s,hs,eb⟩ := (Set.ext_iff.mp eqn b).mp hb
      exact (mem_boxDomains b).mp (eb ▸ hs.2.1 i)
    have rev := (minimal _).2 ⟨U,rfl,multi⟩ sub
    exact (Set.ext_iff.mp eqn z).mp (rev ((mem_boxDomains z).mp ha))
  · exact Or.inl (Classical.not_forall.mp h)

/-- The dichotomy of Lemma 31 without a projection-type assumption when
the dividing congruences of type T separate each parent. -/
theorem separating_table_reduction (minimal : ∀ v, MinimalMulti T (C v) (P v))
    (separates : ∀ v a, a ∈ (P v).elts → ∀ b ∈ (P v).elts, a ≠ b →
      ∃ σ, DividesParent T (P v) σ ∧ ¬ σ.r a b) :
    let E := boxDomains D (fun v => (C v).elts)
    (∃ r, ¬ ∃ row, (net r).Valid E row) ∨ OneConsistent net E := by
  classical
  apply minimal_table_projection hw P C minimal
  intro r h i
  obtain ⟨row,valid⟩ := h
  let z : DomainAt D ((net r).scope i) := ⟨row i,(Finset.mem_filter.mp (valid.2.1 i)).1⟩
  have mem := (mem_boxDomains z).mp (valid.2.1 i)
  have single := singleton_of_separating (minimal _) (separates _) mem
  obtain ⟨U,old,multi⟩ := (minimal ((net r).scope i)).1
  refine ⟨U,old.trans ?_,multi⟩
  ext x
  constructor
  · intro hx
    have e : x = z := (Set.ext_iff.mp single x).mp hx
    exact e.symm ▸ ⟨row,valid,rfl⟩
  · rintro ⟨s,hs,e⟩
    exact (mem_boxDomains x).mp (e ▸ hs.2.1 i)

end ZhukCSP.Simplified
