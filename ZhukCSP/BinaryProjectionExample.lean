import ZhukCSP.GeometricCenters
import ZhukCSP.UniformStrongSteps

namespace ZhukCSP.Simplified.BinaryProjectionExample

/-- A quaternary near-unanimity operation with both lattice operations as
binary minors. -/
def w (x : Fin 4 → Bool) : Bool := (x 0 && x 1) || (x 2 && x 3)

theorem special : SpecialWNU w := by
  have spike_eq (a b : Bool) (i : Fin 4) : w (spike i a b) = a := by
    fin_cases i <;> cases a <;> cases b <;> decide
  exact ⟨⟨by decide,fun a => by cases a <;> rfl,fun a b i j => (spike_eq a b i).trans (spike_eq a b j).symm⟩,
    fun a b i => (spike_eq a _ i).trans (spike_eq a b i).symm⟩

def meetTerm : Term (oneOpSig 4) (Fin 2) := .app () ![.var 0,.var 1,.var 0,.var 1]
def joinTerm : Term (oneOpSig 4) (Fin 2) := .app () ![.var 0,.var 0,.var 1,.var 1]

theorem point_absorbs (b : Bool) : BinaryAbsorbs (singleAlg w) {b} := by
  refine ⟨by decide,Set.subset_univ _,?_,fun _ _ _ => trivial,if b then joinTerm else meetTerm,?_⟩
  · intro s x hx
    have eqn : x = fun _ => b := funext hx
    rw [eqn]; exact special.1.2.1 b
  · intro x j _ inside
    have eqn : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
    rw [eqn] at inside ⊢
    generalize x 0 = a at inside ⊢
    generalize x 1 = c at inside ⊢
    fin_cases j <;> cases b <;> cases a <;> cases c <;>
      first | rfl | exact False.elim (by first | exact Bool.noConfusion (inside 0 (by decide)) | exact Bool.noConfusion (inside 1 (by decide)))

def corners : Set (Bool × Bool) := {(false,true)}

theorem corners_not_binary : ¬ BinaryAbsorbs (singleAlg (prodOp w w)) corners := by
  rintro ⟨_,_,_,_,t,abs⟩
  let p : Fin 2 → Bool × Bool := ![(false,true),(true,false)]
  let q : Fin 2 → Bool × Bool := ![(true,false),(false,true)]
  have h : t.eval (singleAlg (prodOp w w)) p = (false,true) := abs p 1 (fun _ => trivial) (by
    intro i ne; fin_cases i <;> first | rfl | exact (ne rfl).elim)
  have g : t.eval (singleAlg (prodOp w w)) q = (false,true) := abs q 0 (fun _ => trivial) (by
    intro i ne; fin_cases i <;> first | rfl | exact (ne rfl).elim)
  have l : AlgHom (singleAlg (prodOp w w)) (singleAlg w) Prod.fst := fun _ _ => rfl
  have r : AlgHom (singleAlg (prodOp w w)) (singleAlg w) Prod.snd := fun _ _ => rfl
  have eqn : Prod.fst ∘ p = Prod.snd ∘ q := by funext i; fin_cases i <;> rfl
  have fail := (congrArg Prod.fst h).symm.trans ((hom_term l t p).trans
    ((congrArg (t.eval (singleAlg w)) eqn).trans ((hom_term r t q).symm.trans (congrArg Prod.snd g))))
  exact Bool.noConfusion fail

/-- The table has three sorts, with the pair exposed at the first one.
Its parent projections are all onto. The two Boolean restrictions are
individually binary absorbing and the restricted projection is a singleton. -/
def row (p : Bool × Bool) (a b : Bool) := p = (a,b)

theorem row_closed (p : Fin 4 → Bool × Bool) (a b : Fin 4 → Bool)
    (h : ∀ i, row (p i) (a i) (b i)) : row (prodOp w w p) (w a) (w b) :=
  Prod.ext (congrArg w (funext fun i => congrArg Prod.fst (h i)))
    (congrArg w (funext fun i => congrArg Prod.snd (h i)))

theorem row_subdirect :
    (∀ p, ∃ a b, row p a b) ∧ (∀ a, ∃ p b, row p a b) ∧ ∀ b, ∃ p a, row p a b :=
  ⟨fun p => ⟨p.1,p.2,rfl⟩,fun a => ⟨(a,true),true,rfl⟩,fun b => ⟨(false,b),false,rfl⟩⟩

theorem independent_binary_projection :
    BinaryAbsorbs (singleAlg w) {false} ∧ BinaryAbsorbs (singleAlg w) {true} ∧
    (∃ p, row p false true) ∧ {p | row p false true} ≠ Set.univ ∧
    ¬ BinaryAbsorbs (singleAlg (prodOp w w)) {p | row p false true} := by
  refine ⟨point_absorbs _,point_absorbs _,⟨_,rfl⟩,?_,corners_not_binary⟩
  exact fun e => Bool.noConfusion (congrArg Prod.fst (Set.eq_univ_iff_forall.mp e (true,false)))

end ZhukCSP.Simplified.BinaryProjectionExample
