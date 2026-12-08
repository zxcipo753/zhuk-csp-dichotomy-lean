import ZhukCSP.GlobalCongruenceStars

namespace ZhukCSP.Simplified.BooleanIncidence

/-- A Boolean near-unanimity operation with a unary negation section and
a constant section in the last coordinate. -/
def w (x : Fin 5 → Bool) : Bool :=
  if !x 0 && !x 1 && x 2 && x 3 then !(x 4) else (x 0 && x 1) || (x 2 && x 3)

theorem special : SpecialWNU w := by
  have law (a b : Bool) (i : Fin 5) : w (spike i a b) = a := by
    fin_cases i <;> cases a <;> cases b <;> decide
  exact ⟨⟨by decide,fun b => by cases b <;> decide,fun a b i j => (law a b i).trans (law a b j).symm⟩,
    fun a b i => (law a _ i).trans (law a b i).symm⟩

abbrev eqCon := equalityCongruence (singleAlg w)

theorem equality_star (a b : Bool) : congruenceStar eqCon a b := by
  intro Q h
  have neg {u v : Bool} (edge : Q u v) : Q (!u) (!v) := by
    let x (t : Bool) : Fin 5 → Bool := ![false,false,true,true,t]
    have all : ∀ i, Q (x u i) (x v i) := by
      intro i; fin_cases i <;> first | exact edge | exact h.contains _ _ rfl
    exact h.closed () _ _ all
  obtain ⟨u,v,edge,out⟩ := h.strict
  have ne : u ≠ v := out
  cases u <;> cases v <;> first | exact (ne rfl).elim | (
    cases a <;> cases b <;> first | exact h.contains _ _ rfl | exact edge | exact neg edge)

theorem equality_irreducible : IrreducibleCongruence eqCon :=
  ⟨false,true,equality_star _ _,Bool.false_ne_true⟩

/-- Any label of an off-diagonal pair is nonzero. The constant section
takes it to a diagonal pair without changing the sum of labels. -/
theorem no_prime_label (p : Nat) : ¬ Nonempty (PrimeBridgeLabel eqCon p) := by
  rintro ⟨L⟩
  obtain ⟨j,hj⟩ := (L.projection false true).mpr (equality_star _ _)
  let x : Fin 5 → Bool := fun _ => false
  let y : Fin 5 → Bool := ![false,false,false,false,true]
  let z : Fin 5 → ZMod p := ![0,0,0,0,j]
  have rows (i) : L.rel (x i) (y i) (z i) := by
    fin_cases i <;> first | exact hj | exact (L.zero_fiber _ _).mpr rfl
  have h0 := (L.detects (L.closed x y z rows)).mp (by rfl)
  have e : j = 0 := by simpa [z,sumOp,Fin.sum_univ_succ] using h0
  exact Bool.noConfusion ((L.detects hj).mpr e : false = true)

/-- Re-indexing a prime label along an algebra isomorphism preserves its
zero fibre and its star projection. -/
theorem label_of_equiv {A B : Type} {u : Op A k} {v : Op B k} (e : A ≃ B)
    (h : AlgHom (singleAlg u) (singleAlg v) e) {θ : Congruence (singleAlg v)}
    (L : PrimeBridgeLabel (θ.pull h) p) : Nonempty (PrimeBridgeLabel θ p) := by
  have back (x : Fin k → B) : e.symm (v x) = u (e.symm ∘ x) := by
    apply e.injective
    rw [e.apply_symm_apply]
    change v x = e ((singleAlg u).op () (e.symm ∘ x))
    rw [h ()]; exact congrArg v (funext (fun i => (e.apply_symm_apply (x i)).symm))
  refine ⟨{ rel := fun a b z => L.rel (e.symm a) (e.symm b) z
            closed := fun x y z terms => ?_
            projection := fun a b => ?_
            detects := fun {a b z} e' => ?_ }⟩
  · rw [back,back]; exact L.closed _ _ _ terms
  · simpa using (L.projection (e.symm a) (e.symm b)).trans
      (star_pull_iff h e.surjective θ (e.symm a) (e.symm b))
  · have eqn : θ.r (e (e.symm a)) (e (e.symm b)) ↔ z = 0 := L.detects e'
    simpa using eqn

end ZhukCSP.Simplified.BooleanIncidence
