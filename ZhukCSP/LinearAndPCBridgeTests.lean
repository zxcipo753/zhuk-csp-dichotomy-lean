import ZhukCSP.DividingBridgeRigidity
import ZhukCSP.LinearFactorTypes

namespace ZhukCSP.Simplified

variable {X : StrategyCarrier m}

/-- The polynomial clone separates the two entries of a strict bridge row.
Consequently no reflexive self-bridge can identify two distinct diagonal rows. -/
theorem pc_rigid_diagonal (pc : PolynomiallyComplete (algebra X)) :
    RigidDiagonal (equalityCongruence (algebra X)) := by
  classical
  rintro a b ⟨H,rf,ab⟩
  change a = b
  by_contra ne
  obtain ⟨p,q,edge,apart⟩ := H.strictL
  change p.1 ≠ p.2 at apart
  let rows : Set (Fin 4 → X) := {x | H.rel (x 0,x 1) (x 2,x 3)}
  have cl : PowerClosed (algebra X) rows := fun s x hx =>
    H.closed s (fun j => (x j 0,x j 1)) (fun j => (x j 2,x j 3)) hx
  let f : Op X 2 := fun x => if x 0 = a ∧ x 1 = p.1 then a else b
  let z : Fin 2 → Fin 4 → X := ![![a,a,b,b],![p.1,p.2,q.1,q.2]]
  have inside (j : Fin 2) : z j ∈ rows := by fin_cases j; exact ab; exact edge
  have out := polynomial_preserves_reflexive_power cl rf (pc 2 f) z inside
  have bad : H.rel (a,b) (b,b) := by simpa [rows,f,z,Ne.symm ne,apart.symm] using out
  exact ne ((H.detects bad).mpr rfl)

/-- Lemma 7 in the direction from a linear equality congruence to a
self-bridge. Its diagonal is precisely the star, including singleton blocks. -/
theorem linear_star_bridge (lin : LinearEquality X) :
    ∃ H : Bridge (equalityCongruence (algebra X)) (equalityCongruence (algebra X)),
      ∀ a b, H.rel (a,a) (b,b) ↔ congruenceStar (equalityCongruence (algebra X)) a b := by
  obtain ⟨⟨c,d,cd,apart⟩,δ,star,p,_,R,cl,support,charts⟩ := lin
  have diag (a b) (h : δ.r a b) : R a a b b := by
    obtain ⟨_,e,law⟩ := charts a
    exact (law ⟨a,δ.refl _⟩ ⟨a,δ.refl _⟩ ⟨b,h⟩ ⟨b,h⟩).mpr (by simp)
  have ident (a b) (h : δ.r a b) : R a b a b := by
    obtain ⟨_,_,law⟩ := charts a
    exact (law ⟨a,δ.refl _⟩ ⟨b,h⟩ ⟨a,δ.refl _⟩ ⟨b,h⟩).mpr rfl
  have detects (a b c d) (r : R a b c d) : a=b ↔ c=d := by
    obtain ⟨b',c',d'⟩ := support _ _ _ _ r
    obtain ⟨_,e,law⟩ := charts a
    let u : {i : X // δ.r a i} := ⟨a,δ.refl _⟩
    let v : {i : X // δ.r a i} := ⟨b,b'⟩
    let s : {i : X // δ.r a i} := ⟨c,c'⟩
    let t : {i : X // δ.r a i} := ⟨d,d'⟩
    have eqn := (law u v s t).mp r
    have eqzero : e u = e v ↔ e s = e t := sub_eq_zero.symm.trans ((congrArg (· = 0) eqn).to_iff.trans sub_eq_zero)
    exact ⟨fun ab => congrArg Subtype.val (e.injective (eqzero.mp (congrArg e (Subtype.ext ab)))),
      fun cd => congrArg Subtype.val (e.injective (eqzero.mpr (congrArg e (Subtype.ext cd))))⟩
  have r := ident c d ((star _ _).mpr cd)
  let H : Bridge (equalityCongruence (algebra X)) (equalityCongruence (algebra X)) := {
    rel x y := R x.1 x.2 y.1 y.2
    closed := fun _ _ _ h => cl _ _ _ _ h
    stableL := by rintro ⟨a,b⟩ ⟨u,v⟩ _ ⟨ha,hb⟩ h; change a=u at ha; change b=v at hb; subst u; subst v; exact h
    stableR := by rintro _ ⟨a,b⟩ ⟨u,v⟩ ⟨ha,hb⟩ h; change a=u at ha; change b=v at hb; subst u; subst v; exact h
    left_dom := by rintro a b (rfl : a=b); exact ⟨(a,a),diag a a (δ.refl _)⟩
    right_dom := by rintro a b (rfl : a=b); exact ⟨(a,a),diag a a (δ.refl _)⟩
    strictL := ⟨(c,d),(c,d),r,apart⟩
    strictR := ⟨(c,d),(c,d),r,apart⟩
    detects := fun h => detects _ _ _ _ h }
  exact ⟨H,fun a b => ⟨fun h => (star a b).mp (support _ _ _ _ h).2.1,fun h => diag a b ((star a b).mpr h)⟩⟩

theorem linear_not_rigid (lin : LinearEquality X) : ¬ RigidDiagonal (equalityCongruence (algebra X)) := by
  obtain ⟨H,h⟩ := linear_star_bridge lin
  obtain ⟨a,b,ab,ne⟩ := lin.1
  exact fun rig => ne (rig _ _ ⟨H,fun c => (h c c).mpr (fun _ s => s.contains _ _ rfl),(h a b).mpr ab⟩)

end ZhukCSP.Simplified

