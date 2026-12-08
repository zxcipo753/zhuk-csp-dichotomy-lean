import ZhukCSP.CoverClassSpectra

namespace ZhukCSP.Simplified

/-- The final mixed PC/linear step of 42 with every copy of the pinned
variable constrained to the same class. A zero-label witness in one class
and coverage of the classes before imposing zero suffice. -/
theorem zero_lift_shared_pc_class {X : StrategyCarrier m} [Nonempty X] (F : Factor X)
    (ty : DividingType.pc.matches F.target)
    (star : ∀ a b, congruenceStar (equalityCongruence (algebra F.target)) a b) (free : BACFree F.target)
    {I : Type} {v : Op Y (m+2)} {O : Set Y} {read : I → Y → X}
    (hom : ∀ i, AlgHom (singleAlg v) (algebra X) (read i)) [Fact p.Prime]
    (L : LabelledRelaxation v O p) (hi : Idempotent (sumOp (K := ZMod p) (m+2)))
    (old : ∃ b x, x ∈ O ∧ ∀ i, F.map (read i x) = b)
    (cover : ∀ d : F.target, ∃ x z, L.rel x z ∧ ∀ i, F.map (read i x) = d)
    (q : F.target) : ∃ x ∈ O, ∀ i, F.map (read i x) = q := by
  classical
  let R (z : ZMod p) (d : F.target) := ∃ x, L.rel x z ∧ ∀ i, F.map (read i x) = d
  have cl : Compatible (singleAlg (sumOp (m+2))) (algebra F.target) R := by
    intro s z d h
    choose x rel eqn using h
    exact ⟨v x,L.closed s x z rel,fun i => (congrArg F.map (hom i s x)).trans
      (((F.hom s _)).trans (congrArg F.target.op (funext (fun j => eqn j i))))⟩
  obtain ⟨b,x,hx,eb⟩ := old
  have zero : R 0 b := ⟨x,(L.zero _).mpr hx,eb⟩
  obtain ⟨y,z,hy,eqn⟩ := cover q
  by_cases e : z = 0
  · exact ⟨y,(L.zero _).mp (e ▸ hy),eqn⟩
  let values := {s | ∃ d, R s d}
  have closed : IsSubuniverse (singleAlg (sumOp (K := ZMod p) (m+2))) values := by
    intro s a h; choose d hd using h; exact ⟨F.target.op d,cl s a d hd⟩
  have all := prime_sum_subuniverse_full p m hi closed ⟨b,zero⟩ ⟨q,y,hy,eqn⟩ e
  have sd : Subdirect R := ⟨Set.eq_univ_iff_forall.mp all,fun d => by
    obtain ⟨a,j,rel,h⟩ := cover d; exact ⟨j,a,rel,h⟩⟩
  obtain ⟨a,h,atq⟩ := pc_linear_pair F ty star free p hi cl sd 0 q
  exact ⟨a,(L.zero _).mp h,atq⟩

end ZhukCSP.Simplified
