import ZhukCSP.SpanCongruenceBridges
import ZhukCSP.GlobalCongruenceStars

namespace ZhukCSP.Simplified

/-- Every reflexive self-bridge has its diagonal inside the given congruence. -/
def RigidDiagonal {M : Alg S A} (θ : Congruence M) :=
  ∀ a b, optimalDiagonal θ a b → θ.r a b

theorem adjacent_le_rigid {M : Alg S A} {θ φ : Congruence M} (rig : RigidDiagonal θ)
    (irr : IrreducibleCongruence φ) (adj : AdjacentCongruences θ φ) : ∀ a b, φ.r a b → θ.r a b := by
  obtain ⟨H,rf⟩ := adj
  intro a b ab
  have re : ReflexiveBridge H.flip := rf
  exact rig a b ⟨H.comp H.flip irr,rf.comp re irr,(H.comp_diagonal H.flip irr _ _).mpr
    ⟨b,H.stableR ⟨ab,ab⟩ (rf a),rf b⟩⟩

/-- Descend a self-bridge to the actual quotient algebra. Stability makes the
definition independent of the chosen representatives. -/
noncomputable def Factor.quotientBridge {X : StrategyCarrier m} (F : Factor X) (H : Bridge F.kernel F.kernel) :
    Bridge (equalityCongruence (algebra F.target)) (equalityCongruence (algebra F.target)) := by
  let s := Function.surjInv F.onto
  have sec (a) : F.map (s a) = a := Function.rightInverse_surjInv F.onto a
  let R (x y : F.target × F.target) := H.rel (s x.1,s x.2) (s y.1,s y.2)
  have pair (x : X × X) : PairRelated F.kernel x (s (F.map x.1),s (F.map x.2)) :=
    ⟨(sec _).symm,(sec _).symm⟩
  have lift {x y : X × X} (h : H.rel x y) : R (F.map x.1,F.map x.2) (F.map y.1,F.map y.2) :=
    H.stableR (pair y) (H.stableL (pair x) h)
  have eqn (a b) : F.kernel.r (s a) (s b) ↔ a = b := by change F.map (s a) = F.map (s b) ↔ _; rw [sec,sec]
  refine {
    rel := R
    closed := ?_
    stableL := by rintro ⟨a,b⟩ ⟨c,d⟩ _ ⟨ha,hb⟩ h; change a=c at ha; change b=d at hb; subst c; subst d; exact h
    stableR := by rintro _ ⟨a,b⟩ ⟨c,d⟩ ⟨ha,hb⟩ h; change a=c at ha; change b=d at hb; subst c; subst d; exact h
    left_dom := ?_
    right_dom := ?_
    strictL := ?_
    strictR := ?_
    detects := fun {x y} h => (eqn x.1 x.2).symm.trans ((H.detects h).trans (eqn y.1 y.2)) }
  · intro t x y h
    let w (x : Fin ((oneOpSig (m+2)).ar t) → F.target × F.target) :=
      ((algebra X).prod (algebra X)).op t (fun i => (s (x i).1,s (x i).2))
    have image (x) : (F.map (w x).1,F.map (w x).2) = ((algebra F.target).prod (algebra F.target)).op t x := by
      apply Prod.ext <;> exact (F.hom t _).trans (congrArg F.target.op (funext (fun _ => sec _)))
    rw [← image x,← image y]; exact lift (H.closed t _ _ h)
  · rintro a b (rfl : a=b)
    obtain ⟨y,h⟩ := H.left_dom _ _ (F.kernel.refl (s a))
    exact ⟨(F.map y.1,F.map y.2),H.stableR (pair y) h⟩
  · rintro a b (rfl : a=b)
    obtain ⟨x,h⟩ := H.right_dom _ _ (F.kernel.refl (s a))
    exact ⟨(F.map x.1,F.map x.2),H.stableL (pair x) h⟩
  · obtain ⟨x,y,h,n⟩ := H.strictL; exact ⟨_,_,lift h,n⟩
  · obtain ⟨x,y,h,n⟩ := H.strictR; exact ⟨_,_,lift h,n⟩

theorem Factor.rigid_pull {X : StrategyCarrier m} (F : Factor X)
    (rig : RigidDiagonal (equalityCongruence (algebra F.target))) : RigidDiagonal F.kernel := by
  rintro a b ⟨H,rf,hit⟩
  let s := Function.surjInv F.onto
  have pair (x) : PairRelated F.kernel (x,x) (s (F.map x),s (F.map x)) :=
    ⟨(Function.rightInverse_surjInv F.onto _).symm,(Function.rightInverse_surjInv F.onto _).symm⟩
  exact rig _ _ ⟨F.quotientBridge H,fun q => rf (s q),H.stableR (pair b) (H.stableL (pair a) hit)⟩

end ZhukCSP.Simplified

