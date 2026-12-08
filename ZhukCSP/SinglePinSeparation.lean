import ZhukCSP.CoverPrimeRestriction

namespace ZhukCSP.Simplified

/-- Finitely many coordinate pins between a feasible and an infeasible
box have a first loss at one coordinate. Choose an inclusion-maximal
feasible subset so that every missing pin separately kills its solutions. -/
theorem maximal_feasible_pins [Fintype V] {X : Type*} (old : Set X) (inner : V → Set X)
    (start : old.Nonempty) (miss : ¬ ∃ x ∈ old, ∀ v, x ∈ inner v) :
    ∃ F : Finset V, (∃ x ∈ old, ∀ v ∈ F, x ∈ inner v) ∧ (∃ v, v ∉ F) ∧
      ∀ v ∉ F, ¬ ∃ x ∈ old, (∀ i ∈ F, x ∈ inner i) ∧ x ∈ inner v := by
  classical
  let ok (F : Finset V) := ∃ x ∈ old, ∀ i ∈ F, x ∈ inner i
  obtain ⟨a,ha⟩ := start
  obtain ⟨F,_,maximal⟩ := Finite.exists_le_maximal (show ok ∅ from ⟨a,ha,by simp⟩)
  have absent : ∃ v, v ∉ F := by
    by_contra! all
    obtain ⟨x,hx,each⟩ := maximal.1
    exact miss ⟨x,hx,fun v => each v (all v)⟩
  refine ⟨F,maximal.1,absent,fun v out ⟨x,hx,each,hv⟩ => out ?_⟩
  have more : ok (insert v F) := ⟨x,hx,fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ hv) (each i)⟩
  exact maximal.2 more (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)

variable [Fintype A] [Fintype V] {net : J → Table V A} {D : Domains V A} {w : ∀ v, Op (DomainAt D v) k}

def pickedBox (B U : ∀ v, Set (DomainAt D v)) (F : Finset V) : Set (DomainAssignment D) :=
  {x | (∀ v, x v ∈ B v) ∧ ∀ v ∈ F, x v ∈ U v}

/-- Corollary 40 reduced to the incompatible-types conclusion of Lemma 39
on one pin. The weakening is the actual intersection of every strictly
weaker compatible row. Its witness need not solve the original instance. -/
theorem linear_row_noncrucial_of_single_pin {B U : ∀ v, Set (DomainAt D v)}
    (sub : ∀ v, U v ⊆ B v) (r : J)
    (start : ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ B v)
    (miss : ¬ ∃ x ∈ tableSolutions net D, ∀ v, x v ∈ U v)
    (single : ∀ (F : Finset V) (v : V), v ∉ F →
      (∃ x ∈ tableSolutions net D, x ∈ pickedBox B U F) →
      (¬ ∃ x ∈ tableSolutions net D, x ∈ pickedBox B U F ∧ x v ∈ U v) →
      ¬ ∃ x ∈ pickedBox B U F, x v ∈ U v ∧
        (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values) :
    ¬ ∃ x : DomainAssignment D, (∀ v, x v ∈ U v) ∧
      (∀ s, s ≠ r → (net s).Satisfied x.values) ∧ ((net r).cover w).Satisfied x.values := by
  let O : Set (DomainAssignment D) := {x | x ∈ tableSolutions net D ∧ ∀ v, x v ∈ B v}
  obtain ⟨a,ha,hb⟩ := start
  obtain ⟨F,⟨b,ob,bf⟩,⟨v,hv⟩,dead⟩ := maximal_feasible_pins O (fun i => {x | x i ∈ U i})
    ⟨a,ha,hb⟩ (fun ⟨x,ox,h⟩ => miss ⟨x,ox.1,h⟩)
  intro weak
  obtain ⟨x,all,other,h⟩ := weak
  refine single F v hv ⟨b,ob.1,ob.2,bf⟩ ?_ ⟨x,⟨fun i => sub i (all i),fun i _ => all i⟩,all v,other,h⟩
  rintro ⟨y,hy,⟨inside,pins⟩,atv⟩
  exact dead v hv ⟨y,⟨hy,inside⟩,pins,atv⟩

end ZhukCSP.Simplified
