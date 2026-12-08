import ZhukCSP.PrimeBridgeRestriction

namespace ZhukCSP

/-- A total affine relation with one prime-field output is either a full
product or the graph of an affine functional. The input group can have
several prime characteristics, as in the parameter space of Theorem 5.7. -/
theorem prime_graph_or_full [AddCommGroup G] (p : Nat) [Fact p.Prime]
    (R : G → ZMod p → Prop) (total : ∀ x, ∃ z, R x z)
    (heap : ∀ {x y t a b c}, R x a → R y b → R t c → R (x-y+t) (a-b+c)) :
    (∀ x z, R x z) ∨ ∃ (f : G →+ ZMod p) (k : ZMod p), ∀ x z, R x z ↔ z = f x + k := by
  classical
  choose g hg using total
  by_cases single : ∀ x a, R x a → a = g x
  · right
    have law (x y) : g x - g 0 + g y = g (x+y) :=
      single _ _ (by simpa using heap (hg x) (hg 0) (hg y))
    let f : G →+ ZMod p := {
      toFun := fun x => g x - g 0
      map_zero' := sub_self _
      map_add' := fun x y => by rw [← law]; abel }
    refine ⟨f,g 0,fun x z => ?_⟩
    change R x z ↔ z = g x - g 0 + g 0
    rw [sub_add_cancel]
    exact ⟨single x z,fun e => e.symm ▸ hg x⟩
  · left
    push Not at single
    obtain ⟨x,a,ha,ne⟩ := single
    let U := {z : ZMod p | R x z}
    have closed : HeapClosed U := fun _ h _ h' _ h'' => by simpa [U] using heap h h' h''
    obtain ⟨L,hL⟩ := prime_module_coset p closed (show g x ∈ U from hg x)
    have diff := (hL a).mp ha
    have fiber (z : ZMod p) : R x z := by
      apply (hL z).mpr
      simpa [smul_eq_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] using L.smul_mem ((z-g x)/(a-g x)) diff
    intro y z
    have both := heap (hg y) (hg x) (fiber (z-g y+g x))
    rwa [sub_add_cancel,show g y-g x+(z-g y+g x) = z by abel] at both

/-- Setting the output to zero gives either no parameters, all parameters,
or one level set of a *surjective* additive functional (index exactly p). -/
theorem prime_zero_hyperplane [AddCommGroup G] (p : Nat) [Fact p.Prime]
    (R : G → ZMod p → Prop) (total : ∀ x, ∃ z, R x z)
    (heap : ∀ {x y t a b c}, R x a → R y b → R t c → R (x-y+t) (a-b+c)) :
    (∀ x, ¬ R x 0) ∨ (∀ x, R x 0) ∨
      ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ ∀ x, R x 0 ↔ f x = c := by
  classical
  rcases prime_graph_or_full p R total heap with full | ⟨f,k,eqn⟩
  · exact Or.inr (Or.inl (fun x => full x 0))
  by_cases nz : ∃ x, f x ≠ 0
  · obtain ⟨x,hx⟩ := nz
    let L := f.range.toZModSubmodule p
    have all (z : ZMod p) : z ∈ L := by
      simpa [smul_eq_mul,div_mul_cancel₀ z hx] using L.smul_mem (z/f x) (show f x ∈ L from ⟨x,rfl⟩)
    refine Or.inr (Or.inr ⟨f,-k,all,fun x => ?_⟩)
    rw [eqn,eq_neg_iff_add_eq_zero,eq_comm]
  · push Not at nz
    by_cases e : k = 0
    · exact Or.inr (Or.inl (fun x => (eqn x 0).mpr (by simp [nz,e])))
    · exact Or.inl (fun x h => e (by simpa [nz] using ((eqn x 0).mp h).symm))

/-- Project actual witnesses of a labelled weakening onto parameters and the
prime label. Compatibility of the two maps supplies the heap argument for
5.7 even when the original tables are not saturated in their quotient. -/
theorem affine_parameter_lifting [AddCommGroup G] (p m : Nat) [Fact p.Prime]
    (paramId : Idempotent (sumOp (K := G) (m+2)))
    (labelId : Idempotent (sumOp (K := ZMod p) (m+2))) {M : Alg (oneOpSig (m+2)) X}
    {param : X → G} {label : X → ZMod p}
    (hP : AlgHom M (singleAlg (sumOp (m+2))) param)
    (hL : AlgHom M (singleAlg (sumOp (m+2))) label) (onto : Function.Surjective param) :
    let lifts := fun g => ∃ x, param x = g ∧ label x = 0
    (∀ g, ¬ lifts g) ∨ (∀ g, lifts g) ∨
      ∃ (f : G →+ ZMod p) (c : ZMod p), Function.Surjective f ∧ ∀ g, lifts g ↔ f g = c := by
  let R (g : G) (z : ZMod p) := ∃ x, param x = g ∧ label x = z
  apply prime_zero_hyperplane p R (fun g => by obtain ⟨x,rfl⟩ := onto g; exact ⟨_,x,rfl,rfl⟩)
  rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ ⟨z,rfl,rfl⟩
  let inputs : Fin (m+2) → X := Fin.cons x (Fin.cons z (fun _ => y))
  have mapInputs {Y : Type} (f : X → Y) : f ∘ inputs = Fin.cons (f x) (Fin.cons (f z) (fun _ => f y)) := by
    funext i; refine Fin.cases rfl (fun j => ?_) i; exact Fin.cases rfl (fun _ => rfl) j
  refine ⟨M.op () inputs,?_,?_⟩
  · exact (hP () inputs).trans ((congrArg (sumOp (m+2)) (mapInputs param)).trans (sum_heap_minor m paramId ..))
  · exact (hL () inputs).trans ((congrArg (sumOp (m+2)) (mapInputs label)).trans (sum_heap_minor m labelId ..))

end ZhukCSP
