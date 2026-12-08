import ZhukCSP.LinkedBridges
import ZhukCSP.Central

namespace ZhukCSP

abbrev DomainAssignment (D : Domains V A) := (v : V) → DomainAt D v

def DomainAssignment.values {D : Domains V A} (x : DomainAssignment D) (v : V) : A := (x v).val

/-- A table over its variable domains is compatible with the possibly
different operations on those domains. -/
def Table.CompatibleOn (q : Table V A) (D : Domains V A) (w : ∀ v, Op (DomainAt D v) m) :=
  ∀ x : Fin m → (j : Fin q.arity) → DomainAt D (q.scope j),
    (∀ k, (fun j => (x k j).val) ∈ q.rows) →
    (fun j => (w (q.scope j) (fun k => x k j)).val) ∈ q.rows

abbrev Table.Tail (q : Table V A) (D : Domains V A) (i : Fin q.arity) :=
  (j : {k : Fin q.arity // k ≠ i}) → DomainAt D (q.scope j.val)

def Table.fill (q : Table V A) {D : Domains V A} (i : Fin q.arity) (a : DomainAt D (q.scope i))
    (b : q.Tail D i) (j : Fin q.arity) : DomainAt D (q.scope j) :=
  if h : j = i then h.symm ▸ a else b ⟨j,h⟩

def Table.splitRow (q : Table V A) (D : Domains V A) (i : Fin q.arity)
    (a : DomainAt D (q.scope i)) (b : q.Tail D i) := (fun j => (q.fill i a b j).val) ∈ q.rows

def Table.tailOf (q : Table V A) {D : Domains V A} (i : Fin q.arity) (x : DomainAssignment D) :
    q.Tail D i := fun j => x (q.scope j.val)

theorem Table.splitRow_iff (q : Table V A) {D : Domains V A} (i : Fin q.arity) (x : DomainAssignment D) :
    q.splitRow D i (x (q.scope i)) (q.tailOf i x) ↔ q.Satisfied x.values := by
  unfold splitRow Satisfied
  have eqn : (fun j => (q.fill i (x (q.scope i)) (q.tailOf i x) j).val) = x.values ∘ q.scope := by
    funext j; by_cases e : j=i
    · subst j; simp [fill,DomainAssignment.values]
    · simp [fill,tailOf,e,DomainAssignment.values]
  rw [eqn]

theorem Table.compatible_splitRow (q : Table V A) {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (i : Fin q.arity) (cl : q.CompatibleOn D w) : Compatible (singleAlg (w (q.scope i)))
      (singleAlg (piOp (fun j : {k // k ≠ i} => w (q.scope j.val)))) (q.splitRow D i) := by
  intro s a b h
  have row := cl (fun k => q.fill i (a k) (b k)) h
  change (fun j => (q.fill i (w _ a) (piOp _ b) j).val) ∈ q.rows
  convert row using 1
  funext j; by_cases e : j=i
  · subst j; simp [fill]
  · simp only [fill,dite_eq_right e,piOp]; rfl

theorem splitRow_left_total {net : J → Table V A} {D : Domains V A}
    (one : OneConsistent net D) (r : J) (i : Fin (net r).arity) (a : DomainAt D ((net r).scope i)) :
    ∃ b, (net r).splitRow D i a b := by
  obtain ⟨t,ht,eqn⟩ := one _ a.property r i rfl
  let b : (net r).Tail D i := fun j => ⟨t j.val,ht.2.1 _⟩
  refine ⟨b,?_⟩
  have e : (fun j => ((net r).fill i a b j).val) = t := by
    funext j; by_cases h : j=i
    · subst j; simpa [Table.fill] using eqn.symm
    · simp [Table.fill,h,b]
  change (fun j => ((net r).fill i a b j).val) ∈ (net r).rows
  rw [e]; exact ht.1

theorem table_external_closed {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) m}
    (cl : ∀ r, (net r).CompatibleOn D w) (r : J) :
    IsSubuniverse (singleAlg (piOp w)) {x : DomainAssignment D | ∀ j, j ≠ r → (net j).Satisfied x.values} :=
  fun _ x h j ne => cl j (fun k i => x k ((net j).scope i)) (fun k => h k j ne)

end ZhukCSP
