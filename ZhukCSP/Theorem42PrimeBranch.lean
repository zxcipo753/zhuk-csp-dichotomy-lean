import ZhukCSP.FullStarFactors
import ZhukCSP.PrimeOccurrenceRelaxation
import ZhukCSP.PCLinearSeparation

namespace ZhukCSP.Simplified

/-- The empty/full/single-class projection issue in 42 is resolved at the
carrier of the *dividing congruence*. Coverage of all its classes in the
weakening yields a solution in the requested class with zero label. -/
theorem zero_lift_pc_class {X : StrategyCarrier m} [Nonempty X] {C : Subalg X}
    (F : Factor X) (ty : DividingType.pc.matches F.target)
    (star : ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b) (free : BACFree F.target)
    {q : F.target} (cls : C.elts = {x | F.map x = q})
    {u : Op Y (m+2)} {O : Set Y} {read : Y → X} (hom : AlgHom (singleAlg u) (algebra X) read)
    [Fact p.Prime] (L : LabelledRelaxation u O p) (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (old : O.Nonempty) (cover : ∀ d : F.target, ∃ x z, L.rel x z ∧ F.map (read x) = d) :
    ∃ x ∈ O, read x ∈ C.elts := by
  classical
  obtain ⟨a,b,_,ne⟩ := ty.1
  let _ : Nontrivial F.target := ⟨a,b,ne⟩
  have pc := (full_star_pc_iff free star).mp ty
  obtain ⟨y,z,weak,e⟩ := cover q
  have hh : AlgHom (singleAlg u) (algebra F.target) (F.map ∘ read) :=
    fun s v => (congrArg F.map (hom s v)).trans (F.hom s _)
  obtain ⟨x,h,eqn⟩ := L.restrict_pc (I := Unit) hi (fun _ => F.target.special) (fun _ => free.relational)
    (fun _ => free.1) (fun _ => pc) (f := fun _ => F.map ∘ read) (fun _ => hh) (fun _ => cover) old weak
  exact ⟨x,h,(Set.ext_iff.mp cls _).mpr ((eqn ()).trans e)⟩

/-- In the single-pin case the last obstruction in 42 is the properness
of a mixed subdirect relation between a full-star PC factor and a prime
sum label. This specializes the PC/L alternative of Corollary 22. -/
theorem pc_linear_pair {X : StrategyCarrier m} [Nonempty X] (F : Factor X) (ty : DividingType.pc.matches F.target)
    (star : ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b) (free : BACFree F.target)
    (p : Nat) [Fact p.Prime] (hi : Idempotent (sumOp (K := ZMod p) (m+2))) {R : ZMod p → F.target → Prop}
    (cl : Compatible (singleAlg (sumOp (m+2))) (algebra F.target) R) (sd : Subdirect R) : ∀ a b, R a b := by
  obtain ⟨a,b,_,ne⟩ := ty.1
  let _ : Nontrivial F.target := ⟨a,b,ne⟩
  exact pc_prime_pair_full p m hi F.target.special free.1 ((full_star_pc_iff free star).mp ty) cl sd

end ZhukCSP.Simplified
