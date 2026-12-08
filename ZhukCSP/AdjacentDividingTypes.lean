import ZhukCSP.UniformStarPrime
import ZhukCSP.DividingTypeIsomorphisms

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

theorem Factor.rigid_of_nonlinear (F : Factor X) (irr : IrreducibleCongruence F.kernel)
    (nonlinear : ¬ LinearEquality F.target) : RigidDiagonal F.kernel := by
  classical
  exact F.rigid_pull (Classical.byContradiction (fun n => nonlinear ((linear_iff_nonrigid (F.irreducible_iff.mp irr)).mpr n)))

/-- Adjacent factors with a pair separated by both kernels in both stars
have the same type. In the nonlinear case their global kernels coincide. -/
theorem adjacent_factor_linearity (F G : Factor X) (a : IrreducibleCongruence F.kernel)
    (b : IrreducibleCongruence G.kernel) (adj : AdjacentCongruences F.kernel G.kernel)
    (cross : ∃ x y, congruenceStar F.kernel x y ∧ congruenceStar G.kernel x y ∧
      ¬ F.kernel.r x y ∧ ¬ G.kernel.r x y) : LinearEquality F.target ↔ LinearEquality G.target := by
  classical
  obtain ⟨x,y,s,t,l,r⟩ := cross
  obtain ⟨H,rf⟩ := adj
  constructor
  · intro lin; by_contra nl
    have same := rigid_adjacent_agree (G.rigid_of_nonlinear b nl) a ⟨H.flip,rf⟩ ⟨x,y,s,r⟩
    exact nl ((G.linear_iff_of_kernel F same).mpr lin)
  · intro lin; by_contra nl
    have same := rigid_adjacent_agree (F.rigid_of_nonlinear a nl) b ⟨H,rf⟩ ⟨x,y,t,l⟩
    exact nl ((F.linear_iff_of_kernel G same).mpr lin)

theorem DividingType.transfer {t : DividingType} {X Y : StrategyCarrier m} (ty : t.matches X)
    (irr : IrreducibleCongruence (equalityCongruence (algebra Y))) (e : LinearEquality X ↔ LinearEquality Y) :
    t.matches Y := by
  refine ⟨irr,?_⟩; cases t with
  | dividing => trivial
  | linear => exact e.mp ty.2
  | pc => exact fun h => ty.2 (e.mpr h)

theorem Factor.step_matches {C B : Subalg X} {t} (F : Factor X) (st : StepAt (.factor t) F.kernel C B) :
    t.matches F.target := by
  obtain ⟨_,G,det,ty,_,_,_⟩ := st
  have lin := F.linear_iff_of_kernel G det
  have eqn : F.kernel = G.kernel := congruence_ext_rel det
  exact DividingType.transfer ty (F.irreducible_iff.mp (eqn.symm ▸ G.irreducible_iff.mpr ty.1)) lin.symm

theorem retag_dividing_step {C B : Subalg X} {t} (G : Factor X)
    (st : StepAt (.factor .dividing) G.kernel C B) (ty : t.matches G.target) :
    StepAt (.factor t) G.kernel C B := by
  obtain ⟨p,F,k,old,star,free,q,cls⟩ := st
  exact ⟨p,F,k,DividingType.transfer ty old.1 (G.linear_iff_of_kernel F k),star,free,q,cls⟩

end ZhukCSP.Simplified

