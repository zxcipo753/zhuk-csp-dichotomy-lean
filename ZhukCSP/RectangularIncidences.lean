import ZhukCSP.ConstraintCovers
import ZhukCSP.IncidenceAdjacency

namespace ZhukCSP

abbrev ConLe {M : Alg S A} (θ φ : Congruence M) := ∀ a b, θ.r a b → φ.r a b

def Table.mentions (q : Table V A) (v : V) := v ∈ Set.range q.scope

/-- Incidence congruences are the shared-tail relations of the actual
tables. Entries off a scope play no role in the transformations. -/
structure RectangularIncidences (net : J → Table V A) (D : Domains V A)
    (w : ∀ v, Op (DomainAt D v) m) where
  con : J → ∀ v, Congruence (singleAlg (w v))
  shared : ∀ r i a b, (con r ((net r).scope i)).r a b ↔ Shared ((net r).splitRow D i) a b
  rect : ∀ r i, RectangularAt ((net r).splitRow D i)

noncomputable def RectangularIncidences.ofTables {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (one : OneConsistent net D) (cl : ∀ r, (net r).CompatibleOn D w)
    (distinct : ∀ r, Function.Injective (net r).scope) (hr : ∀ r i, RectangularAt ((net r).splitRow D i)) :
    RectangularIncidences net D w := by
  classical
  let atCol (r : J) (i : Fin (net r).arity) := rectangularCongruence
    ((net r).compatible_splitRow i (cl r)) (splitRow_left_total one r i) (hr r i)
  let family (r : J) (v : V) : Congruence (singleAlg (w v)) :=
    if h : (net r).mentions v then h.choose_spec ▸ atCol r h.choose
    else { toSetoid := ⊥, compat := fun s _ _ h => congrArg ((singleAlg (w v)).op s) (funext h) }
  refine ⟨family,fun r i => ?_,hr⟩
  have h : (net r).mentions ((net r).scope i) := ⟨i,rfl⟩
  have eqn (j) (e : (net r).scope j = (net r).scope i) :
      (e ▸ atCol r j : Congruence (singleAlg (w ((net r).scope i)))) = atCol r i := by
    obtain rfl := distinct r e; rfl
  have hg : family r ((net r).scope i) = atCol r i := by
    unfold family; rw [dite_eq_left h]; exact eqn _ h.choose_spec
  intro a b
  rw [hg]; rfl

theorem Table.split_local (q : Table V A) {D : Domains V A} (i : Fin q.arity) (x : q.Local D) :
    q.splitRow D i (x i) (fun j => x j.val) ↔ x ∈ q.typedRows D := by
  have e : q.fill i (x i) (fun j => x j.val) = x := by
    funext j; by_cases h : j=i
    · subst j; simp [Table.fill]
    · simp [Table.fill,h]
  unfold Table.splitRow; rw [e]; rfl

theorem RectangularIncidences.replace_one {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w) (r : J)
    (i : Fin (net r).arity) {x y : (net r).Local D} (hx : x ∈ (net r).typedRows D)
    (rel : (H.con r ((net r).scope i)).r (y i) (x i)) (same : ∀ j, j ≠ i → y j = x j) :
    y ∈ (net r).typedRows D := by
  obtain ⟨z,hy,hz⟩ := (H.shared r i _ _).mp rel
  apply ((net r).split_local i y).mp
  have e : (fun j : {l // l ≠ i} => y j.val) = (fun j : {l // l ≠ i} => x j.val) := funext fun j => same j.val j.property
  rw [e]
  exact H.rect r i hy hz (((net r).split_local i x).mpr hx)

theorem RectangularIncidences.saturated {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w) (r : J)
    {x y : (net r).Local D} (hx : x ∈ (net r).typedRows D)
    (rel : ∀ i, (H.con r ((net r).scope i)).r (y i) (x i)) : y ∈ (net r).typedRows D := by
  classical
  let z (F : Finset (Fin (net r).arity)) (i) := if i ∈ F then y i else x i
  have aux (F : Finset (Fin (net r).arity)) : z F ∈ (net r).typedRows D := by
    induction F using Finset.induction_on with
    | empty => simpa [z] using hx
    | insert i F hi ih =>
      apply H.replace_one r i ih
      · simpa [z,hi] using rel i
      · intro j ne; simp [z,ne]
  simpa [z] using aux Finset.univ

def RectangularIncidences.minVars {net : J → Table V A} {D : Domains V A}
    {w : ∀ v, Op (DomainAt D v) m} (H : RectangularIncidences net D w) (Ω : Set J) : Set V :=
  {v | ∃ r ∈ Ω, (net r).mentions v ∧ ∀ k, (net k).mentions v →
    ConLe (H.con k v) (H.con r v) → ConLe (H.con r v) (H.con k v)}

end ZhukCSP
