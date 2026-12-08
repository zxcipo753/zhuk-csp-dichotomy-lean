import ZhukCSP.BooleanKey
import ZhukCSP.GeometricCenters

namespace ZhukCSP.Simplified.ThreeValueFactor

abbrev A := Fin 3

def countAt (x : Fin 7 → A) (a : A) : Nat :=
  (Finset.univ.filter (fun i => x i=a)).card

/-- The pair {0,1} carries parity. Each pair containing 2 carries a
self-dual near-unanimity operation. Three different constants in the
last positions expose the table selector on the first four positions. -/
def w (x : Fin 7 → A) : A :=
  if x 4=0 ∧ x 5=1 ∧ x 6=2 then ![x 1,x 2,x 3] (x 0)
  else if countAt x 2=0 then if countAt x 1 % 2=0 then 0 else 1
  else if countAt x 2 ∈ ({2,3,6,7} : Finset Nat) then 2
  else if countAt x 0=0 then 1 else 0

theorem special : SpecialWNU w := by
  exact ⟨⟨by decide,by unfold Idempotent; decide,by decide⟩,by decide⟩

theorem polynomially_complete : PolynomiallyComplete (singleAlg w) := by
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨.var (.inr (f Fin.elim0)),fun x => congrArg f (Subsingleton.elim _ _)⟩
  | succ n ih =>
    intro f
    have tail (a : A) : IsPolynomial (singleAlg w) (fun x : Fin (n+1) → A => f (Fin.cons a (Fin.tail x))) :=
      polynomial_comp (f := fun u : Tuple A n => f (Fin.cons a u))
        (g := fun i (x : Tuple A (n+1)) => x i.succ)
        (ih (fun u => f (Fin.cons a u))) (fun i => polynomial_proj _ i.succ)
    choose t h using tail
    let ts : Fin 7 → Term (oneOpSig 7) (Fin (n+1) ⊕ A) :=
      ![.var (.inl 0),t 0,t 1,t 2,.var (.inr 0),.var (.inr 1),.var (.inr 2)]
    refine ⟨.app () ts,fun x => ?_⟩
    let z := fun i => (ts i).eval (singleAlg w) (Sum.elim x id)
    change w z = f x
    have sel : w z = ![z 1,z 2,z 3] (x 0) := ite_eq_left (show z 4=0 ∧ z 5=1 ∧ z 6=2 from ⟨rfl,rfl,rfl⟩)
    rw [sel]
    have es : ![z 1,z 2,z 3] = fun a => f (Fin.cons a (Fin.tail x)) := by
      funext j; fin_cases j <;> first | exact h 0 x | exact h 1 x | exact h 2 x
    rw [es]
    exact congrArg f (Fin.cons_self_tail x)

def exchange (a b x y : A) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)

set_option maxRecDepth 3500 in
theorem exchange_closed (a b : A) : Compatible (singleAlg w) (singleAlg w) (exchange a b) := by
  have check : ∀ (a b : A) (s : Fin 7 → Bool),
      exchange a b (w (fun i => if s i then a else b)) (w (fun i => if s i then b else a)) := by
    intro u v
    unfold exchange
    fin_cases u <;> fin_cases v <;> decide
  intro _ x y h
  let s (i : Fin 7) := decide (x i=a ∧ y i=b)
  have eqn i : x i=(if s i then a else b) ∧ y i=(if s i then b else a) := by
    by_cases e : x i=a ∧ y i=b
    · simp [s,e]
    · simpa [s,e] using (h i).resolve_left e
  exact ((congrArg₂ (exchange a b) (congrArg w (funext fun i => (eqn i).1))
    (congrArg w (funext fun i => (eqn i).2))).mpr (check a b s))

theorem binary_free : BinaryFree (singleAlg w) := by
  intro U ab ⟨a,ha⟩
  apply Set.eq_univ_iff_forall.mpr; intro b
  obtain ⟨_,_,_,_,t,law⟩ := ab
  let x : Fin 2 → A := ![b,a]
  let y : Fin 2 → A := ![a,b]
  have hx := law x 0 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact ha | exact (ne rfl).elim)
  have hy := law y 1 (fun _ => trivial) (fun i ne => by fin_cases i <;> first | exact ha | exact (ne rfl).elim)
  rcases compatible_term (exchange_closed a b) t (x := x) (y := y) (fun i => by
    fin_cases i <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩) with h | h
  · exact h.2 ▸ hy
  · exact h.1 ▸ hx

end ZhukCSP.Simplified.ThreeValueFactor
