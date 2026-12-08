import ZhukCSP.GeometricEssential

namespace ZhukCSP.Simplified

/-- Zhuk, Corollary 7.10.2. Pack every ternary absorption test into a coordinate
of a finite power. The three projections witness an essential triple if no
single term meets all of the tests. -/
theorem geometric_ternary_absorbs [Fintype A] {w : Op A m} {C : Set A} (idem : Idempotent w) (hc : Central (singleAlg w) C) :
    TernaryAbsorbs (singleAlg w) C := by
  classical
  refine ⟨by decide,Set.subset_univ _,(Classical.choose_spec hc.absorbs).2.2.1,fun _ _ _ => Set.mem_univ _,?_⟩
  by_cases ne : C.Nonempty
  · let T := A × C × C
    have : Nonempty T := by obtain ⟨a,ha⟩ := ne; exact ⟨a,⟨a,ha⟩,⟨a,ha⟩⟩
    let u : Op (T → A) m := piOp (fun _ => w)
    let U : Set (T → A) := {x | ∀ i, x i ∈ C}
    have hU : Central (singleAlg u) U := central_box (f := fun (i : T) (x : T → A) => x i)
      (fun _ _ _ => rfl) (fun _ => hc)
    let args (p : T) : Tuple A 3 := ![p.1,p.2.1.val,p.2.2.val]
    let args' (p : T) : Tuple A 3 := ![p.2.1.val,p.1,p.2.2.val]
    let args'' (p : T) : Tuple A 3 := ![p.2.1.val,p.2.2.val,p.1]
    let M := singleAlg w
    let rel (x : T → A) (y : Unit → T → A) (z : T → A) := ∃ t : Term (oneOpSig m) (Fin 3),
      (∀ p, t.eval M (args p) = x p) ∧ (∀ p, t.eval M (args' p) = y () p) ∧ (∀ p, t.eval M (args'' p) = z p)
    by_contra noTerm
    apply (geometric_no_essential_triple (fun a => funext (fun i => idem (a i))) hU).false
    refine ⟨rel,?_,?_,?_,?_,?_⟩
    · intro x y z h; choose t ht ht' ht'' using h
      exact ⟨.app () t,fun p => congrArg w (funext (fun j => ht j p)),
        fun p => congrArg w (funext (fun j => ht' j p)),fun p => congrArg w (funext (fun j => ht'' j p))⟩
    · rintro x y z ⟨t,ht,ht',ht''⟩ hx hy hz
      apply noTerm; refine ⟨t,?_⟩
      intro a j _ ha
      have eta : ![a 0,a 1,a 2] = a := by funext i; fin_cases i <;> rfl
      fin_cases j
      · let p : T := (a 0,⟨a 1,ha 1 (by decide)⟩,⟨a 2,ha 2 (by decide)⟩)
        exact eta ▸ ((ht p).symm ▸ hx p : t.eval M (args p) ∈ C)
      · let p : T := (a 1,⟨a 0,ha 0 (by decide)⟩,⟨a 2,ha 2 (by decide)⟩)
        exact eta ▸ ((ht' p).symm ▸ hy () p : t.eval M (args' p) ∈ C)
      · let p : T := (a 2,⟨a 0,ha 0 (by decide)⟩,⟨a 1,ha 1 (by decide)⟩)
        exact eta ▸ ((ht'' p).symm ▸ hz p : t.eval M (args'' p) ∈ C)
    · exact ⟨_,_,_,⟨.var 0,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun _ p => p.2.1.property,fun p => p.2.1.property⟩
    · exact ⟨_,_,_,⟨.var 2,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun p => p.2.2.property,fun _ p => p.2.2.property⟩
    · intro j; exact ⟨_,fun _ p => args' p 1,_,⟨.var 1,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩,
        fun p => p.2.1.property,fun p => p.2.2.property,fun i hi => (hi (Subsingleton.elim i j)).elim⟩
  · refine ⟨.var 0,fun x j _ h => ?_⟩
    by_cases e : (0 : Fin 3) = j
    · exact (ne ⟨x 1,h 1 (by subst j; decide)⟩).elim
    · exact h 0 e

end ZhukCSP.Simplified
