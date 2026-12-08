import ZhukCSP.CopyFormulas

namespace ZhukCSP

variable {I : Type} {A : I → Type}

/-- Coordinatewise unary polymorphisms of a heterogeneous relation. -/
def UnaryVectorPreserves (R : Set ((i : I) → A i)) (f : (i : I) → A i → A i) :=
  ∀ x ∈ R, (fun i => f i (x i)) ∈ R

def unaryOrbit (R : Set ((i : I) → A i)) (a : (i : I) → A i) : Set ((i : I) → A i) :=
  {x | ∃ f, UnaryVectorPreserves R f ∧ ∀ i, f i (a i) = x i}

def KeyTuple (R : Set ((i : I) → A i)) (a : (i : I) → A i) :=
  a ∉ R ∧ ∀ b ∉ R, a ∈ unaryOrbit R b

/-- One variable for every input value and coordinate. Each old row
contributes one copy asserting that the vector of unary maps preserves it. -/
noncomputable def orbitFormula [Finite I] [∀ i, Finite (A i)] (R : Set ((i : I) → A i))
    (a : (i : I) → A i) : CopyFormula I := by
  classical
  exact ⟨A,R,fun i => inferInstance,inferInstance,fun r i => if r.val i = a i then none else some (r.val i)⟩

theorem orbitFormula_defines [Finite I] [∀ i, Finite (A i)] (R : Set ((i : I) → A i)) (a : (i : I) → A i) :
    (orbitFormula R a).defines R = unaryOrbit R a := by
  classical
  ext x
  constructor
  · rintro ⟨h,rows⟩
    let f (i) (z : A i) := if z = a i then x i else h i z
    refine ⟨f,fun z hz => ?_,fun i => by simp [f]⟩
    have e : (fun i => f i (z i)) = (orbitFormula R a).read x h ⟨z,hz⟩ := by
      funext i; by_cases eqn : z i = a i <;> simp [Option.elim,CopyFormula.read,orbitFormula,f,eqn]
    exact e.symm ▸ rows ⟨z,hz⟩
  · rintro ⟨f,good,map⟩
    refine ⟨f,fun r => ?_⟩
    have e : (orbitFormula R a).read x f r = fun i => f i (r.val i) := by
      funext i; by_cases eqn : r.val i = a i <;> simp [Option.elim,CopyFormula.read,orbitFormula,eqn,map]
    exact e.symm ▸ good r.val r.property

def copyRelations (R : Set ((i : I) → A i)) : Set (Set ((i : I) → A i)) :=
  {Q | ∃ F : CopyFormula I, F.defines R = Q}

theorem copyRelations_subst {R Q : Set ((i : I) → A i)} (rep : Q ∈ copyRelations R) (F : CopyFormula I) :
    F.defines Q ∈ copyRelations R := by
  obtain ⟨G,rfl⟩ := rep
  exact ⟨F.subst G,F.defines_subst G R⟩

/-- The maximality argument of 8.12.1 uses only genuine copy formulas.
For each missing tuple its orbit contains the whole old relation and itself. -/
theorem keyTuple_of_maximal_copy [Finite I] [∀ i, Finite (A i)] {R Q : Set ((i : I) → A i)}
    (rep : Q ∈ copyRelations R) {a} (miss : a ∉ Q)
    (maximal : ∀ T ∈ copyRelations R, Q ⊂ T → a ∈ T) : KeyTuple Q a := by
  classical
  refine ⟨miss,fun b hb => ?_⟩
  have sub : Q ⊆ unaryOrbit Q b := fun x hx => ⟨fun i _ => x i,fun _ _ => hx,fun _ => rfl⟩
  have bb : b ∈ unaryOrbit Q b := ⟨fun _ => id,fun _ h => h,fun _ => rfl⟩
  have rep' := copyRelations_subst rep (orbitFormula Q b)
  rw [orbitFormula_defines] at rep'
  exact maximal _ rep' (lt_of_le_of_ne sub (fun e => hb (e.symm ▸ bb)))

end ZhukCSP
